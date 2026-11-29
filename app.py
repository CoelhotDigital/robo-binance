"""
TRADEBOT-01 - Robô Binance + Central de Comando (arquivo único para a Vercel).

Rotas:  /dashboard (painel)  /api/status  /api/market  /api/config  /api/control
        /api/test-connection  /api/auth/*  /api/cron (uma rodada do robô)

Modos:  dry (simulação, preços reais) | testnet (conta teste Binance) | live (conta real)
"""
import os
import json
import time
import hmac
import hashlib
import secrets
import logging
import traceback
import urllib.request
from datetime import datetime, timezone
from functools import wraps

import ccxt
import pandas as pd
from flask import Flask, Response, jsonify, redirect, request

logging.basicConfig(level=logging.INFO, format="%(levelname)s | %(message)s")
log = logging.getLogger("bot")

MODES = ("dry", "testnet", "live")
TIMEFRAMES = ("1m", "3m", "5m", "15m", "30m", "1h", "2h", "4h")
STABLES = {"USDC", "FDUSD", "TUSD", "BUSD", "DAI", "USDP", "EUR", "USD1", "USDE", "USDT"}
LEVERAGED_SUFFIX = ("UP", "DOWN", "BULL", "BEAR")
SCAN_BUDGET = 235  # segundos (a função da Vercel aceita até 300)


def now_iso():
    return datetime.now(timezone.utc).isoformat()


def today():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


# =========================== ARMAZENAMENTO ===========================
LOCAL_DIR = "/tmp/tradebot"
_MEM = {}  # contadores e travas locais (quando não há banco)


def _rconf():
    """Acha as credenciais REST do Upstash, mesmo com prefixo personalizado (ex.: STORAGE_KV_REST_API_URL)."""
    env = os.environ
    url = env.get("KV_REST_API_URL") or env.get("UPSTASH_REDIS_REST_URL")
    tok = env.get("KV_REST_API_TOKEN") or env.get("UPSTASH_REDIS_REST_TOKEN")
    if not (url and tok):
        for k, v in env.items():
            if not v:
                continue
            if k.endswith("KV_REST_API_URL") or k.endswith("UPSTASH_REDIS_REST_URL"):
                url = url or v
            elif k.endswith("KV_REST_API_TOKEN") or k.endswith("UPSTASH_REDIS_REST_TOKEN"):
                tok = tok or v
    if url and not url.startswith("http"):
        url = "https://" + url
    return url, tok


def redis_ok():
    return all(_rconf())


def redis_env_names():
    """Só os NOMES das variáveis relacionadas (nunca os valores), para diagnóstico."""
    return sorted(k for k in os.environ if any(x in k for x in ("KV_", "REDIS", "UPSTASH")))


def _redis(*cmd):
    url, tok = _rconf()
    req = urllib.request.Request(
        url.rstrip("/"),
        data=json.dumps([str(x) for x in cmd]).encode(),
        headers={"Authorization": f"Bearer {tok}", "Content-Type": "application/json"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=10) as r:
        return json.loads(r.read())["result"]


# ---------- Postgres (Neon, Supabase, Vercel Postgres...) ----------
_DBSEL = ("DATABASE_URL", "POSTGRES_URL", "POSTGRES_URL_NON_POOLING", "POSTGRES_PRISMA_URL", "DATABASE_URL_UNPOOLED")
_DB = {"conn": None, "ready": False}
_DB_ALLOWED = {"sslmode", "connect_timeout", "channel_binding", "application_name", "sslrootcert"}


def _dsn():
    """Acha a URL do Postgres (qualquer prefixo) e remove parâmetros que o driver não aceita (ex.: supa=...)."""
    env, url = os.environ, ""
    for k in _DBSEL:
        if env.get(k, "").startswith(("postgres://", "postgresql://")):
            url = env[k]
            break
    if not url:
        for k, v in sorted(env.items()):
            if v.startswith(("postgres://", "postgresql://")):
                url = v
                break
    if not url:
        return ""
    base, _, q = url.partition("?")
    keep = [p for p in q.split("&") if p and p.split("=")[0] in _DB_ALLOWED]
    return base + ("?" + "&".join(keep) if keep else "")


def db_env_names():
    """Só os NOMES das variáveis que parecem de banco (nunca os valores), para diagnóstico."""
    return sorted(k for k, v in os.environ.items()
                  if k in _DBSEL or v.startswith(("postgres://", "postgresql://"))
                  or any(x in k for x in ("POSTGRES", "DATABASE", "NEON", "SUPABASE")))


def db_ok():
    return bool(_dsn())


def _db_connect():
    try:
        import psycopg
    except ImportError as e:
        raise RuntimeError("O driver do Postgres (psycopg) não está instalado. Confira o requirements.txt.") from e
    c = psycopg.connect(_dsn(), autocommit=True, connect_timeout=10, prepare_threshold=None)  # sem prepared statements: compatível com pgbouncer
    return c


def _db_exec(sql, params=(), fetch=False):
    """Executa 1 comando. Reabre a conexão se ela caiu (funções serverless congelam conexões)."""
    for attempt in (0, 1):
        try:
            if _DB["conn"] is None or getattr(_DB["conn"], "closed", False):
                _DB["conn"], _DB["ready"] = _db_connect(), False
            c = _DB["conn"]
            if not _DB["ready"]:
                c.execute("CREATE TABLE IF NOT EXISTS tb_kv (k TEXT PRIMARY KEY, v TEXT NOT NULL, exp DOUBLE PRECISION)")
                _DB["ready"] = True
            cur = c.execute(sql, params)
            return (cur.fetchall() if fetch else cur.rowcount)
        except Exception:
            try:
                if _DB["conn"] is not None:
                    _DB["conn"].close()
            except Exception:
                pass
            _DB["conn"] = None
            if attempt:
                raise


def _db_get(key):
    rows = _db_exec("SELECT v, exp FROM tb_kv WHERE k = %s", (key,), fetch=True)
    if not rows or (rows[0][1] is not None and rows[0][1] < time.time()):
        return None
    return rows[0][0]


def _db_set(key, raw):
    _db_exec("INSERT INTO tb_kv (k, v, exp) VALUES (%s, %s, NULL) ON CONFLICT (k) DO UPDATE SET v = EXCLUDED.v, exp = NULL", (key, raw))


def _db_lock(name, ttl):
    k, now = "lock:" + name, time.time()
    _db_exec("DELETE FROM tb_kv WHERE k = %s AND exp IS NOT NULL AND exp < %s", (k, now))
    return _db_exec("INSERT INTO tb_kv (k, v, exp) VALUES (%s, '1', %s) ON CONFLICT (k) DO NOTHING", (k, now + ttl)) == 1


def _db_unlock(name):
    _db_exec("DELETE FROM tb_kv WHERE k = %s", ("lock:" + name,))


def _db_counter_get(key):
    rows = _db_exec("SELECT v, exp FROM tb_kv WHERE k = %s", ("ctr:" + key,), fetch=True)
    return int(rows[0][0]) if rows and rows[0][1] is not None and rows[0][1] >= time.time() else 0


def _db_counter_incr(key, ttl):
    now = time.time()
    rows = _db_exec(
        "INSERT INTO tb_kv (k, v, exp) VALUES (%s, '1', %s) ON CONFLICT (k) DO UPDATE SET "
        "v = CASE WHEN tb_kv.exp < %s THEN '1' ELSE CAST(CAST(tb_kv.v AS INTEGER) + 1 AS TEXT) END, "
        "exp = CASE WHEN tb_kv.exp < %s THEN EXCLUDED.exp ELSE tb_kv.exp END RETURNING v",
        ("ctr:" + key, now + ttl, now, now), fetch=True)
    return int(rows[0][0])



def storage_ok():
    """Há armazenamento permanente (Postgres ou Redis)?"""
    return db_ok() or all(_rconf())


def storage_kind():
    return "postgres" if db_ok() else "redis" if all(_rconf()) else "temporário"


def _lpath(key):
    os.makedirs(LOCAL_DIR, exist_ok=True)
    return os.path.join(LOCAL_DIR, key.replace("/", "_").replace(":", "_") + ".json")


def kv_get(key, default=None):
    if db_ok():
        raw = _db_get(key)
    elif redis_ok():
        raw = _redis("GET", key)
    else:
        p = _lpath(key)
        raw = open(p).read() if os.path.exists(p) else None
    return json.loads(raw) if raw else default


def kv_set(key, obj):
    raw = json.dumps(obj)
    if db_ok():
        _db_set(key, raw)
    elif redis_ok():
        _redis("SET", key, raw)
    else:
        with open(_lpath(key), "w") as f:
            f.write(raw)


def acquire_lock(name, ttl=280):
    """Evita duas rodadas ao mesmo tempo (importante para não duplicar ordens)."""
    if db_ok():
        return _db_lock(name, ttl)
    if redis_ok():
        return _redis("SET", "tb:lock:" + name, "1", "NX", "EX", ttl) == "OK"
    now = time.time()
    if _MEM.get("lock:" + name, 0) > now:
        return False
    _MEM["lock:" + name] = now + ttl
    return True


def release_lock(name):
    if db_ok():
        try:
            _db_unlock(name)
        except Exception:
            pass
    elif redis_ok():
        try:
            _redis("DEL", "tb:lock:" + name)
        except Exception:
            pass
    else:
        _MEM.pop("lock:" + name, None)


def counter_get(key):
    if db_ok():
        return _db_counter_get(key)
    if redis_ok():
        return int(_redis("GET", key) or 0)
    v = _MEM.get(key)
    return v[0] if v and v[1] > time.time() else 0


def counter_incr(key, ttl):
    if db_ok():
        return _db_counter_incr(key, ttl)
    if redis_ok():
        n = int(_redis("INCR", key))
        if n == 1:
            _redis("EXPIRE", key, ttl)
        return n
    v = _MEM.get(key)
    n = (v[0] + 1) if v and v[1] > time.time() else 1
    _MEM[key] = (n, v[1] if v and v[1] > time.time() else time.time() + ttl)
    return n


# ============================ CONFIGURAÇÃO ============================
DEFAULT_CFG = {
    "mode": "dry",
    "setup_done": False,         # só vira True ao concluir o assistente de configuração
    "enabled": True,
    "timeframe": "15m",
    "top_n": 100,
    "quote": "USDT",
    "start_cash": 1000.0,
    "risk_per_trade": 1.0,       # % do capital arriscado por operação
    "max_position_pct": 20.0,    # % máximo do capital numa só moeda
    "max_open": 5,
    "daily_loss_limit": 3.0,     # % - para de abrir trades no dia
    "atr_stop": 1.5,
    "atr_target": 3.0,
    "trailing": False,
    "trail_atr": 1.0,
    "stop_on_exchange": True,    # ordem de stop real na Binance (testnet/real)
    "ema_fast": 20,
    "ema_slow": 50,
    "ema_trend": 200,
    "rsi_period": 14,
    "rsi_entry": 45.0,
    "atr_period": 14,
    "vol_ratio": 1.3,
    "fee": 0.1,                  # % por ordem
    "slippage": 0.05,            # % (simulação)
    "blacklist": [],
    "whitelist": [],
    "strategy": {"type": "builtin", "entry": {"logic": "all", "rules": []}, "exit": {"logic": "any", "rules": []}},
    "keys": {"testnet": {"key": "", "secret": ""}, "live": {"key": "", "secret": ""}},
    "cron_token": "",
}
NUM = {
    "start_cash": (10, 1e9), "risk_per_trade": (0.05, 10), "max_position_pct": (1, 100),
    "max_open": (1, 20), "daily_loss_limit": (0.5, 50), "atr_stop": (0.3, 10),
    "atr_target": (0.3, 30), "trail_atr": (0.3, 10), "ema_fast": (2, 100), "ema_slow": (3, 300),
    "ema_trend": (5, 500), "rsi_period": (2, 50), "rsi_entry": (10, 90), "atr_period": (2, 50),
    "vol_ratio": (0, 10), "top_n": (5, 100), "fee": (0, 1), "slippage": (0, 2),
}
INTS = {"max_open", "ema_fast", "ema_slow", "ema_trend", "rsi_period", "atr_period", "top_n"}
BOOLS = ("enabled", "trailing", "stop_on_exchange", "setup_done")


def load_cfg():
    stored = kv_get("tb:cfg", {}) or {}
    cfg = json.loads(json.dumps(DEFAULT_CFG))
    for k, v in stored.items():
        if k == "keys":
            for env in ("testnet", "live"):
                cfg["keys"][env].update((v or {}).get(env, {}))
        elif k in cfg:
            cfg[k] = v
    if stored and "setup_done" not in stored:  # instalações antigas já configuradas
        cfg["setup_done"] = True
    return cfg


def save_cfg(cfg):
    kv_set("tb:cfg", cfg)


def get_keys(cfg, mode):
    k = cfg["keys"].get(mode, {}).get("key", "")
    s = cfg["keys"].get(mode, {}).get("secret", "")
    if not (k and s):  # reserva: variáveis de ambiente
        pre = "BINANCE_TESTNET_" if mode == "testnet" else "BINANCE_"
        k = os.environ.get(pre + "API_KEY", "")
        s = os.environ.get(pre + "API_SECRET", "")
    return k, s


def mask(key):
    return ("••••" + key[-4:]) if key else ""


def public_cfg(cfg, admin=False):
    out = {k: v for k, v in cfg.items() if k not in ("keys", "cron_token")}
    out["keys"] = {}
    for env in ("testnet", "live"):
        k, s = get_keys(cfg, env)
        out["keys"][env] = {"set": bool(k and s), "hint": mask(k)} if admin else {"set": bool(k and s)}
    if admin:
        out["cron_token"] = cfg.get("cron_token", "")
    return out


def norm_list(v):
    if isinstance(v, str):
        v = v.replace(";", ",").replace(" ", ",").split(",")
    out = []
    for x in v or []:
        x = str(x).strip().upper().split("/")[0]
        if x and x not in out:
            out.append(x)
    return out


def update_cfg(cfg, inc):
    """Valida e aplica mudanças em cfg. Retorna mensagem de erro ou None."""
    for k, (lo, hi) in NUM.items():
        if k in inc and inc[k] not in (None, ""):
            try:
                v = float(inc[k])
            except (TypeError, ValueError):
                return f"Valor inválido em '{k}'."
            if not (lo <= v <= hi):
                return f"'{k}' deve estar entre {lo} e {hi}."
            cfg[k] = int(round(v)) if k in INTS else v
    for k in BOOLS:
        if k in inc:
            cfg[k] = bool(inc[k])
    if "timeframe" in inc:
        if inc["timeframe"] not in TIMEFRAMES:
            return "Timeframe inválido."
        cfg["timeframe"] = inc["timeframe"]
    for k in ("blacklist", "whitelist"):
        if k in inc:
            cfg[k] = norm_list(inc[k])
    if "strategy" in inc:
        try:
            cfg["strategy"] = clean_strategy(inc["strategy"])
        except (ValueError, TypeError, KeyError, AttributeError) as e:
            return f"Regras inválidas: {e}"
    if not (cfg["ema_fast"] < cfg["ema_slow"] < cfg["ema_trend"]):
        return "As médias precisam seguir: EMA rápida < EMA lenta < EMA de tendência."
    for env in ("testnet", "live"):
        kk = (inc.get("keys") or {}).get(env) or {}
        if kk.get("clear"):
            cfg["keys"][env] = {"key": "", "secret": ""}
            continue
        if str(kk.get("key", "")).strip():
            cfg["keys"][env]["key"] = str(kk["key"]).strip()
        if str(kk.get("secret", "")).strip():
            cfg["keys"][env]["secret"] = str(kk["secret"]).strip()
    if "mode" in inc and inc["mode"] != cfg["mode"]:
        m = inc["mode"]
        if m not in MODES:
            return "Modo inválido."
        old = kv_get("tb:state:" + cfg["mode"]) or {}
        if old.get("positions"):
            return "Feche as posições abertas do modo atual antes de trocar de modo."
        if m != "dry":
            k, s = get_keys(cfg, m)
            if not (k and s):
                return f"Salve as chaves API do modo '{m}' antes de ativá-lo."
        if m == "live" and inc.get("live_confirm") != "OPERAR REAL":
            return "Para operar na conta real digite exatamente: OPERAR REAL"
        cfg["mode"] = m
    return None


# ============================== ACESSO ================================
def hash_pw(pw, salt):
    return hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), 120_000).hex()


def env_admin_pw():
    return os.environ.get("ADMIN_PASSWORD") or os.environ.get("CRON_SECRET") or ""


def auth_configured():
    return bool(env_admin_pw()) or bool(kv_get("tb:auth"))


def bearer():
    h = request.headers.get("Authorization", "")
    return h[7:] if h.startswith("Bearer ") else ""


def client_ip():
    return (request.headers.get("x-forwarded-for") or request.remote_addr or "?").split(",")[0].strip()


def admin_ok():
    sent = bearer()
    if not sent:
        return False
    env = env_admin_pw()
    if env and hmac.compare_digest(sent, env):
        return True
    rec = kv_get("tb:auth")
    return bool(rec) and hmac.compare_digest(hash_pw(sent, rec["salt"]), rec["hash"])


def admin_only(fn):
    @wraps(fn)
    def wrapper(*a, **k):
        ip = client_ip()
        if counter_get("tb:fail:" + ip) >= 15:
            return jsonify({"error": "Muitas tentativas erradas. Aguarde 15 minutos."}), 429
        if not admin_ok():
            if bearer():
                counter_incr("tb:fail:" + ip, 900)
            return jsonify({"error": "Não autorizado. Entre com a senha de administrador."}), 401
        return fn(*a, **k)
    return wrapper


# ============================== EXCHANGE ==============================
_MK = {}  # cache dos mercados por modo (reaproveitado enquanto a função estiver "quente")


def build_exchange(mode, cfg, signed):
    opts = {"enableRateLimit": True, "options": {"defaultType": "spot", "adjustForTimeDifference": True}}
    if signed:
        k, s = get_keys(cfg, mode)
        if not (k and s):
            raise RuntimeError(f"Chaves API do modo '{mode}' não configuradas.")
        opts["apiKey"], opts["secret"] = k, s
    ex = ccxt.binance(opts)
    if mode == "testnet":
        ex.set_sandbox_mode(True)
    cached = _MK.get(mode)
    if cached and time.time() - cached[0] < 3600:
        ex.set_markets(cached[1])
    else:
        ex.load_markets()
        _MK[mode] = (time.time(), ex.markets)
    if signed:
        try:
            ex.load_time_difference()
        except Exception:
            pass
    return ex


def data_mode(mode):
    return "testnet" if mode == "testnet" else "dry"  # dados públicos reais (mainnet) exceto testnet


def universe_rows(ex, cfg, tickers=None):
    tickers = tickers if tickers is not None else ex.fetch_tickers()
    q, bl, wl = cfg["quote"], set(cfg["blacklist"]), set(cfg["whitelist"])
    bases = {m.get("base") for m in ex.markets.values()}
    rows = []
    for sym, t in tickers.items():
        m = ex.markets.get(sym)
        if not m or not m.get("spot") or not m.get("active") or m.get("quote") != q:
            continue
        b = m["base"]
        if b in STABLES or b in bl or (wl and b not in wl):
            continue
        if any(b.endswith(s) and b[: -len(s)] in bases for s in LEVERAGED_SUFFIX):
            continue  # tokens alavancados
        last = t.get("last")
        if not last:
            continue
        rows.append({"sym": sym, "base": b, "last": float(last), "chg": t.get("percentage"),
                     "qv": float(t.get("quoteVolume") or 0)})
    rows.sort(key=lambda r: r["qv"], reverse=True)
    return rows[: int(cfg["top_n"])]


# ============================ INDICADORES ============================
def add_indicators(df, c):
    cl = df["close"]
    df["ef"] = cl.ewm(span=int(c["ema_fast"]), adjust=False).mean()
    df["es"] = cl.ewm(span=int(c["ema_slow"]), adjust=False).mean()
    df["et"] = cl.ewm(span=int(c["ema_trend"]), adjust=False).mean()
    n = int(c["rsi_period"])
    d = cl.diff()
    gain = d.clip(lower=0).ewm(alpha=1 / n, adjust=False).mean()
    loss = (-d.clip(upper=0)).ewm(alpha=1 / n, adjust=False).mean()
    df["rsi"] = 100 - 100 / (1 + gain / loss.replace(0, 1e-12))
    pc = cl.shift()
    tr = pd.concat([df["high"] - df["low"], (df["high"] - pc).abs(), (df["low"] - pc).abs()], axis=1).max(axis=1)
    df["atr"] = tr.ewm(alpha=1 / int(c["atr_period"]), adjust=False).mean()
    df["vr"] = df["volume"] / df["volume"].rolling(20).mean()
    return df


def analyze(df, c):
    """Usa só candles FECHADOS (-2 = último fechado, -3 = anterior)."""
    if len(df) < int(c["ema_trend"]) + 10:
        return None
    last, prev = df.iloc[-2], df.iloc[-3]
    trend = bool(last["ef"] > last["es"] and last["close"] > last["et"])
    vr = float(last["vr"]) if pd.notna(last["vr"]) else 0.0
    sig = bool(trend and prev["rsi"] < c["rsi_entry"] <= last["rsi"] and vr >= c["vol_ratio"] and last["atr"] > 0)
    return {"p": float(last["close"]), "rsi": round(float(last["rsi"]), 1), "tr": trend,
            "vr": round(vr, 2), "sg": sig, "atr": float(last["atr"])}


# ========================= CONSTRUTOR DE REGRAS =========================
# As regras são DADOS (JSON validado contra uma lista fixa de indicadores).
# Não existe eval/exec: ninguém consegue executar código pelo painel.
def _rsi(cl, n):
    d = cl.diff()
    g = d.clip(lower=0).ewm(alpha=1 / n, adjust=False).mean()
    l = (-d.clip(upper=0)).ewm(alpha=1 / n, adjust=False).mean()
    return 100 - 100 / (1 + g / l.replace(0, 1e-12))


def _atr(df, n):
    pc = df["close"].shift()
    tr = pd.concat([df["high"] - df["low"], (df["high"] - pc).abs(), (df["low"] - pc).abs()], axis=1).max(axis=1)
    return tr.ewm(alpha=1 / n, adjust=False).mean()


def _macd(cl, f, s):
    return cl.ewm(span=f, adjust=False).mean() - cl.ewm(span=s, adjust=False).mean()


def _stoch(df, n):
    lo, hi = df["low"].rolling(n).min(), df["high"].rolling(n).max()
    return 100 * (df["close"] - lo) / (hi - lo).replace(0, float("nan"))


_MP = {"fast": (12, 2, 100), "slow": (26, 3, 200)}
_MPS = {"fast": (12, 2, 100), "slow": (26, 3, 200), "signal": (9, 2, 100)}
# id: (rótulo, {parametro: (padrão, mínimo, máximo)}, função)
IND = {
    "close": ("Preço de fechamento", {}, lambda df: df["close"]),
    "open": ("Preço de abertura", {}, lambda df: df["open"]),
    "high": ("Máxima da vela", {}, lambda df: df["high"]),
    "low": ("Mínima da vela", {}, lambda df: df["low"]),
    "volume": ("Volume", {}, lambda df: df["volume"]),
    "ema": ("Média exponencial (EMA)", {"n": (20, 2, 400)}, lambda df, n: df["close"].ewm(span=n, adjust=False).mean()),
    "sma": ("Média simples (SMA)", {"n": (20, 2, 400)}, lambda df, n: df["close"].rolling(n).mean()),
    "rsi": ("RSI", {"n": (14, 2, 100)}, lambda df, n: _rsi(df["close"], n)),
    "atr": ("ATR (volatilidade)", {"n": (14, 2, 100)}, lambda df, n: _atr(df, n)),
    "atr_pct": ("ATR em % do preço", {"n": (14, 2, 100)}, lambda df, n: _atr(df, n) / df["close"] * 100),
    "macd": ("MACD (linha)", dict(_MP), lambda df, fast, slow: _macd(df["close"], fast, slow)),
    "macd_signal": ("MACD (sinal)", dict(_MPS), lambda df, fast, slow, signal: _macd(df["close"], fast, slow).ewm(span=signal, adjust=False).mean()),
    "macd_hist": ("MACD (histograma)", dict(_MPS), lambda df, fast, slow, signal: _macd(df["close"], fast, slow) - _macd(df["close"], fast, slow).ewm(span=signal, adjust=False).mean()),
    "bb_upper": ("Bollinger superior", {"n": (20, 2, 400), "k": (2.0, 0.5, 5.0)}, lambda df, n, k: df["close"].rolling(n).mean() + k * df["close"].rolling(n).std()),
    "bb_lower": ("Bollinger inferior", {"n": (20, 2, 400), "k": (2.0, 0.5, 5.0)}, lambda df, n, k: df["close"].rolling(n).mean() - k * df["close"].rolling(n).std()),
    "volume_ratio": ("Volume ÷ média de volume", {"n": (20, 2, 200)}, lambda df, n: df["volume"] / df["volume"].rolling(n).mean()),
    "roc": ("Variação % em n velas", {"n": (10, 1, 200)}, lambda df, n: df["close"].pct_change(n) * 100),
    "highest": ("Máxima das n velas anteriores", {"n": (20, 2, 400)}, lambda df, n: df["high"].rolling(n).max().shift(1)),
    "lowest": ("Mínima das n velas anteriores", {"n": (20, 2, 400)}, lambda df, n: df["low"].rolling(n).min().shift(1)),
    "stoch_k": ("Estocástico %K", {"n": (14, 2, 100)}, lambda df, n: _stoch(df, n)),
}
INDICATOR_SPEC = [{"id": k, "label": v[0], "params": [{"k": pk, "default": d, "min": lo, "max": hi} for pk, (d, lo, hi) in v[1].items()]}
                  for k, v in IND.items()]
OPS = ("<", ">", "<=", ">=", "cross_up", "cross_down")
DEFAULT_STRATEGY = {"type": "builtin", "entry": {"logic": "all", "rules": []}, "exit": {"logic": "any", "rules": []}}


def clean_operand(o):
    if not isinstance(o, dict):
        raise ValueError("operando inválido")
    if "num" in o:
        v = float(o["num"])
        if abs(v) > 1e9 or v != v:
            raise ValueError("número fora do limite")
        return {"num": v}
    ind = o.get("ind")
    if ind not in IND:
        raise ValueError(f"indicador desconhecido: {ind}")
    given, p = o.get("p") or {}, {}
    for k, (d, lo, hi) in IND[ind][1].items():
        v = float(given.get(k, d))
        if not (lo <= v <= hi):
            raise ValueError(f"{IND[ind][0]}: '{k}' deve estar entre {lo} e {hi}")
        p[k] = int(round(v)) if isinstance(d, int) else v
    return {"ind": ind, "p": p}


def clean_group(g, default_logic):
    g = g if isinstance(g, dict) else {}
    logic = g.get("logic") if g.get("logic") in ("all", "any") else default_logic
    rules = g.get("rules") or []
    if len(rules) > 10:
        raise ValueError("no máximo 10 regras por grupo")
    out = []
    for r in rules:
        if r.get("op") not in OPS:
            raise ValueError("operador inválido")
        out.append({"a": clean_operand(r.get("a")), "op": r["op"], "b": clean_operand(r.get("b"))})
    return {"logic": logic, "rules": out}


def clean_strategy(s):
    s = s if isinstance(s, dict) else {}
    t = s.get("type", "builtin")
    if t not in ("builtin", "custom"):
        raise ValueError("tipo de estratégia inválido")
    out = {"type": t, "entry": clean_group(s.get("entry"), "all"), "exit": clean_group(s.get("exit"), "any")}
    if t == "custom" and not out["entry"]["rules"]:
        raise ValueError("a estratégia personalizada precisa de pelo menos 1 regra de entrada")
    return out


def _operand_series(df, o, cache):
    if "num" in o:
        return pd.Series(o["num"], index=df.index)
    key = json.dumps(o, sort_keys=True)
    if key not in cache:
        cache[key] = IND[o["ind"]][2](df, **o["p"])
    return cache[key]


def eval_group(df, grp):
    """Série booleana: em cada vela, as regras do grupo são verdadeiras? (E/OU)."""
    if not grp["rules"]:
        return pd.Series(False, index=df.index)
    cache, res = {}, []
    for r in grp["rules"]:
        a, b = _operand_series(df, r["a"], cache), _operand_series(df, r["b"], cache)
        op = r["op"]
        if op == ">":
            s = a > b
        elif op == "<":
            s = a < b
        elif op == ">=":
            s = a >= b
        elif op == "<=":
            s = a <= b
        elif op == "cross_up":
            s = (a > b) & (a.shift(1) <= b.shift(1))
        else:
            s = (a < b) & (a.shift(1) >= b.shift(1))
        res.append(s.fillna(False))
    out = res[0]
    for s in res[1:]:
        out = (out & s) if grp["logic"] == "all" else (out | s)
    return out.fillna(False)


def builtin_signal_series(df, c):
    trend = (df["ef"] > df["es"]) & (df["close"] > df["et"])
    cross = (df["rsi"].shift(1) < c["rsi_entry"]) & (df["rsi"] >= c["rsi_entry"])
    return (trend & cross & (df["vr"] >= c["vol_ratio"]) & (df["atr"] > 0)).fillna(False)


def analyze_custom(df, c):
    """Mesmo formato de analyze(), mas o sinal vem das regras do usuário (vela fechada = -2)."""
    if len(df) < 60:
        return None
    sig = eval_group(df, c["strategy"]["entry"])
    last = df.iloc[-2]
    atr = float(last["atr"]) if pd.notna(last["atr"]) else 0.0
    vr = float(last["vr"]) if pd.notna(last["vr"]) else 0.0
    return {"p": float(last["close"]), "rsi": round(float(last["rsi"]), 1) if pd.notna(last["rsi"]) else 50.0,
            "tr": bool(last["ef"] > last["es"] and last["close"] > last["et"]), "vr": round(vr, 2),
            "sg": bool(sig.iloc[-2]) and atr > 0, "atr": atr}


def analyze_any(df, c):
    return analyze_custom(df, c) if c["strategy"]["type"] == "custom" else analyze(df, c)


# ------------------------------ backtest ------------------------------
def simulate(df, entry_sig, exit_sig, c, warm):
    """Simula 1 moeda: entra na ABERTURA da vela seguinte ao sinal; stop/alvo por ATR; saída por sinal opcional."""
    fee, n = c["fee"] / 100, len(df)
    o, h, l, cl = df["open"].values, df["high"].values, df["low"].values, df["close"].values
    ts, atr = df["ts"].values, df["atr"].values
    es = entry_sig.values
    xs = exit_sig.values if exit_sig is not None else None
    trades, pos = [], None
    for j in range(warm, n):
        if pos:
            if j < pos["i0"]:
                continue
            px, why = None, None
            if l[j] <= pos["stop"]:
                px, why = min(pos["stop"], o[j]), "STOP"
            elif h[j] >= pos["target"]:
                px, why = max(pos["target"], o[j]), "ALVO"
            elif xs is not None and xs[j]:
                px, why = cl[j], "SINAL"
            elif c["trailing"] and h[j] >= pos["entry"] + pos["sd"]:
                pos["stop"] = max(pos["stop"], h[j] - c["trail_atr"] * pos["atr"])
            if px is not None:
                ret = px / pos["entry"] - 1 - fee * (1 + px / pos["entry"])
                trades.append({"ret": ret, "sdp": pos["sd"] / pos["entry"], "why": why, "t0": int(ts[pos["i0"]]),
                               "t1": int(ts[j]), "hold": j - pos["i0"] + 1})
                pos = None
            continue
        if es[j] and j + 1 < n and atr[j] == atr[j] and atr[j] > 0:
            sd = c["atr_stop"] * atr[j]
            if sd > 0 and o[j + 1] > 0:
                pos = {"i0": j + 1, "entry": o[j + 1], "stop": o[j + 1] - sd, "target": o[j + 1] + c["atr_target"] * atr[j],
                       "sd": sd, "atr": atr[j]}
    return trades


def run_backtest(cfg, n_sym, budget=50):
    t0 = time.time()
    ex = build_exchange("dry", cfg, False)  # dados públicos reais da Binance
    rows = universe_rows(ex, cfg)[:n_sym]
    strat, tf = cfg["strategy"], cfg["timeframe"]
    custom = strat["type"] == "custom"
    all_tr, per, bh, firsts, lasts, ncand = [], [], [], [], [], []
    for r in rows:
        if time.time() - t0 > budget:
            break
        raw = ex.fetch_ohlcv(r["sym"], tf, limit=1000)
        df = add_indicators(pd.DataFrame(raw, columns=["ts", "open", "high", "low", "close", "volume"]), cfg)
        warm = 60 if custom else int(cfg["ema_trend"]) + 10
        if len(df) <= warm + 10:
            continue
        entry = eval_group(df, strat["entry"]) if custom else builtin_signal_series(df, cfg)
        exit_ = eval_group(df, strat["exit"]) if custom and strat["exit"]["rules"] else None
        trs = simulate(df, entry, exit_, cfg, warm)
        for t in trs:
            t["sym"] = r["sym"]
        all_tr += trs
        wins = [t for t in trs if t["ret"] > 0]
        per.append({"sym": r["sym"], "trades": len(trs), "wins": len(wins), "ret": round(sum(t["ret"] for t in trs) * 100, 2)})
        bh.append((df["close"].iloc[-1] / df["close"].iloc[warm] - 1) * 100)
        firsts.append(int(df["ts"].iloc[warm]))
        lasts.append(int(df["ts"].iloc[-1]))
        ncand.append(len(df))
    risk, maxp = cfg["risk_per_trade"] / 100, cfg["max_position_pct"] / 100
    all_tr.sort(key=lambda t: t["t1"])
    eq, curve, peak, mdd = 100.0, [], 100.0, 0.0
    for t in all_tr:
        frac = min(maxp, risk / t["sdp"]) if t["sdp"] > 0 else 0
        eq *= 1 + frac * t["ret"]
        peak = max(peak, eq)
        mdd = max(mdd, (peak - eq) / peak * 100)
        curve.append({"t": t["t1"], "v": round(eq, 3)})
    wins = [t["ret"] for t in all_tr if t["ret"] > 0]
    loss = [t["ret"] for t in all_tr if t["ret"] <= 0]
    gl = abs(sum(loss))
    why = {}
    for t in all_tr:
        why[t["why"]] = why.get(t["why"], 0) + 1
    iso = lambda ms: datetime.fromtimestamp(ms / 1000, timezone.utc).isoformat()
    return {"ok": True, "timeframe": tf, "strategy": strat["type"], "symbols": len(per),
            "candles": int(sum(ncand) / len(ncand)) if ncand else 0,
            "from": iso(min(firsts)) if firsts else None, "to": iso(max(lasts)) if lasts else None,
            "metrics": {"trades": len(all_tr), "win_rate": round(len(wins) / len(all_tr) * 100, 1) if all_tr else 0,
                        "profit_factor": round(sum(wins) / gl, 2) if gl else None, "total_return": round(eq - 100, 2),
                        "max_dd": round(mdd, 2), "avg_trade": round(sum(t["ret"] for t in all_tr) / len(all_tr) * 100, 2) if all_tr else 0,
                        "best": round(max([t["ret"] for t in all_tr], default=0) * 100, 2),
                        "worst": round(min([t["ret"] for t in all_tr], default=0) * 100, 2),
                        "avg_hold": round(sum(t["hold"] for t in all_tr) / len(all_tr), 1) if all_tr else 0,
                        "buy_hold": round(sum(bh) / len(bh), 2) if bh else 0, "exits": why},
            "per_symbol": sorted(per, key=lambda x: -x["ret"]), "equity": curve[-200:] if len(curve) > 200 else curve,
            "seconds": round(time.time() - t0, 1)}


# ================================ ROBÔ ================================
def default_state(cfg, mode):
    dry = mode == "dry"
    return {"cash_total": cfg["start_cash"] if dry else 0.0, "positions": {}, "day": today(),
            "day_start_equity": None, "start_equity": cfg["start_cash"] if dry else None,
            "history": [], "last_scan": 0, "equity_curve": [], "events": [], "scan_table": {},
            "scan_ts": None, "last_run": None, "wallet": None}


def add_event(mode, kind, msg):
    try:
        st = kv_get("tb:state:" + mode) or default_state(load_cfg(), mode)
        st["events"] = (st.get("events", []) + [{"t": now_iso(), "k": kind, "m": msg}])[-200:]
        kv_set("tb:state:" + mode, st)
    except Exception:
        traceback.print_exc()


class Bot:
    def __init__(self, cfg=None):
        self.cfg = self.c = cfg or load_cfg()
        self.mode = self.c["mode"]
        self.skey = "tb:state:" + self.mode
        self.state = kv_get(self.skey) or default_state(self.c, self.mode)
        self.ex = None
        self.last_px = {}
        self.cash_total = self.cash_free = 0.0

    # ---- utilidades ----
    def ev(self, kind, msg):
        self.state["events"] = (self.state["events"] + [{"t": now_iso(), "k": kind, "m": msg}])[-200:]
        log.info("%s | %s", kind, msg)

    def save(self):
        kv_set(self.skey, self.state)

    def _cash(self, d):
        self.cash_total += d
        self.cash_free += d

    def prepare(self):
        self.ex = build_exchange(self.mode, self.cfg, self.mode != "dry")
        if self.mode == "dry":
            self.cash_total = self.cash_free = float(self.state["cash_total"])
        else:
            bal = self.ex.fetch_balance()
            q = self.c["quote"]
            self.cash_total = float(bal["total"].get(q, 0) or 0)
            self.cash_free = float(bal["free"].get(q, 0) or 0)
            self.state["wallet"] = {"free": round(self.cash_free, 2), "total": round(self.cash_total, 2), "t": now_iso()}
            self.reconcile(bal)

    def reconcile(self, bal):
        """Conferência com a corretora: remove posições cuja moeda não existe mais na carteira
        (vendidas manualmente na Binance, por exemplo), evitando 'posições fantasma'."""
        try:
            for sym in list(self.state["positions"]):
                p = self.state["positions"][sym]
                held = float(bal["total"].get(sym.split("/")[0], 0) or 0)
                if held < p["qty"] * 0.5:
                    px = self.last_px.get(sym) or p["entry"]
                    self.state["history"] = (self.state["history"] + [{
                        "sym": sym, "reason": "EXTERNO", "pnl": 0.0, "pct": 0.0, "entry": p["entry"],
                        "exit": px, "qty": p["qty"], "time": now_iso()}])[-500:]
                    del self.state["positions"][sym]
                    self.ev("aviso", f"{sym}: saldo da moeda não encontrado na Binance; posição removida do robô (vendida fora dele?).")
        except Exception as e:
            self.ev("aviso", f"Conferência de saldo falhou: {str(e)[:100]}")

    def tickers_for(self, syms):
        if not syms:
            return {}
        try:
            t = self.ex.fetch_tickers(list(syms))
            out = {s: float(v["last"]) for s, v in t.items() if v.get("last")}
        except Exception as e:
            self.ev("aviso", f"Preços indisponíveis: {str(e)[:120]}")
            out = {}
        self.last_px.update(out)
        return out

    def equity(self):
        eq = self.cash_total
        for s, p in self.state["positions"].items():
            eq += p["qty"] * (self.last_px.get(s) or p["entry"])
        return eq

    def daily_loss_hit(self):
        base = self.state.get("day_start_equity")
        return bool(base) and self.equity() <= base * (1 - self.c["daily_loss_limit"] / 100)

    # ---- ordens ----
    def buy(self, sym, qty, price):
        fee, slip = self.c["fee"] / 100, self.c["slippage"] / 100
        if self.mode == "dry":
            fill = price * (1 + slip)
            self._cash(-qty * fill * (1 + fee))
            return qty, fill
        ex = self.ex
        qty = float(ex.amount_to_precision(sym, qty))
        o = ex.create_market_buy_order(sym, qty)
        filled = float(o.get("filled") or qty)
        avg = float(o.get("average") or price)
        base, net = ex.markets[sym]["base"], filled
        for f in (o.get("fees") or []):
            if f and f.get("currency") == base:
                net -= float(f.get("cost") or 0)
        self._cash(-filled * avg)
        return float(ex.amount_to_precision(sym, net)), avg

    def sell(self, sym, qty, price):
        fee, slip = self.c["fee"] / 100, self.c["slippage"] / 100
        if self.mode == "dry":
            fill = price * (1 - slip)
            self._cash(qty * fill * (1 - fee))
            return fill
        ex = self.ex
        base = ex.markets[sym]["base"]
        free = float(ex.fetch_balance()["free"].get(base, 0) or 0)
        q = float(ex.amount_to_precision(sym, min(qty, free)))
        if q <= 0:
            raise RuntimeError("sem saldo da moeda para vender")
        o = ex.create_market_sell_order(sym, q)
        avg = float(o.get("average") or price)
        self._cash(float(o.get("cost") or q * avg) * (1 - fee))
        return avg

    def place_stop(self, sym, qty, stop):
        ex = self.ex
        q = float(ex.amount_to_precision(sym, qty))
        sp = float(ex.price_to_precision(sym, stop))
        try:
            return ex.create_order(sym, "market", "sell", q, None, {"stopLossPrice": sp})["id"]
        except Exception as e1:
            try:
                lim = float(ex.price_to_precision(sym, stop * 0.995))
                return ex.create_order(sym, "limit", "sell", q, lim, {"stopPrice": sp})["id"]
            except Exception as e2:
                self.ev("aviso", f"{sym}: stop na exchange falhou ({str(e2)[:90]}); usando checagem por candles")
                return None

    def cancel_stop(self, sym, p):
        if self.mode != "dry" and p.get("stop_id"):
            try:
                self.ex.cancel_order(p["stop_id"], sym)
            except Exception:
                pass
            p["stop_id"] = None

    # ---- posições ----
    def close_pos(self, sym, reason, price_hint, filled=None):
        p = self.state["positions"][sym]
        if filled is None:
            self.cancel_stop(sym, p)
            exit_price = self.sell(sym, p["qty"], price_hint)
        else:
            exit_price = filled
        fees = self.c["fee"] / 100 * (p["entry"] + exit_price) * p["qty"]
        pnl = (exit_price - p["entry"]) * p["qty"] - fees
        self.state["history"] = (self.state["history"] + [{
            "sym": sym, "reason": reason, "pnl": round(pnl, 4),
            "pct": round((exit_price / p["entry"] - 1) * 100, 2), "entry": p["entry"],
            "exit": exit_price, "qty": p["qty"], "time": now_iso()}])[-500:]
        del self.state["positions"][sym]
        tag = {"ALVO": "ALVO ✔", "STOP": "STOP ✖", "MANUAL": "FECHADA", "SINAL": "SAÍDA POR SINAL"}.get(reason, reason)
        self.ev("saida", f"{tag} {sym} @ {exit_price:.6g} | {pnl:+.2f} USDT")

    def trail(self, sym, p, hh):
        r = p["entry"] - p["init_stop"]
        if r <= 0 or hh < p["entry"] + r:
            return
        new = hh - self.c["trail_atr"] * p["atr"]
        if new <= p["stop"]:
            return
        if self.mode != "dry":
            if p.get("stop_id") and (new - p["stop"]) < 0.2 * p["atr"]:
                return
            self.cancel_stop(sym, p)
            p["stop_id"] = self.place_stop(sym, p["qty"], new) if self.c["stop_on_exchange"] else None
        p["stop"] = new
        self.ev("trailing", f"{sym}: stop móvel subiu para {new:.6g}")

    def exit_signal(self, sym, p):
        """Regras de SAÍDA do usuário, avaliadas na última vela fechada (só velas abertas depois da entrada)."""
        st = self.c["strategy"]
        if st["type"] != "custom" or not st["exit"]["rules"]:
            return False
        raw = self.ex.fetch_ohlcv(sym, self.c["timeframe"], limit=300)
        df = add_indicators(pd.DataFrame(raw, columns=["ts", "open", "high", "low", "close", "volume"]), self.c)
        if len(df) < 60 or int(df.iloc[-2]["ts"]) < int(p["entry_ms"]):
            return False
        if bool(eval_group(df, st["exit"]).iloc[-2]):
            self.ev("info", f"{sym}: regra de saída verdadeira na vela fechada.")
            return True
        return False

    def manage_positions(self):
        syms = list(self.state["positions"])
        if not syms:
            return
        ticks = self.tickers_for(syms)
        now_ms = int(time.time() * 1000)
        for sym in syms:
            p = self.state["positions"][sym]
            try:
                last = ticks.get(sym)
                if self.mode != "dry" and p.get("stop_id"):
                    o = self.ex.fetch_order(p["stop_id"], sym)
                    if o.get("status") == "closed":
                        px = float(o.get("average") or p["stop"])
                        self.close_pos(sym, "STOP", px, filled=px)
                        continue
                    if o.get("status") in ("canceled", "expired", "rejected"):
                        p["stop_id"] = None
                        self.ev("aviso", f"{sym}: ordem de stop foi cancelada; usando checagem por candles")
                since = int(p.get("checked_ms", p["entry_ms"]))
                candles = self.ex.fetch_ohlcv(sym, "1m", since=since, limit=1000)
                hit, hh = None, p.get("hh", p["entry"])
                for _, _o, hi, lo, _c, _v in candles:
                    hh = max(hh, hi)
                    if not p.get("stop_id") and lo <= p["stop"]:
                        hit = "STOP"
                        break
                    if hi >= p["target"]:
                        hit = "ALVO"
                        break
                if not hit and last:
                    if not p.get("stop_id") and last <= p["stop"]:
                        hit = "STOP"
                    elif last >= p["target"]:
                        hit = "ALVO"
                p["checked_ms"], p["hh"] = now_ms, hh
                if hit:
                    ref = p["stop"] if hit == "STOP" else p["target"]
                    self.close_pos(sym, hit, ref if self.mode == "dry" else (last or ref))
                    continue
                if self.exit_signal(sym, p):
                    self.close_pos(sym, "SINAL", last or p["entry"])
                    continue
                if self.c["trailing"]:
                    self.trail(sym, p, hh)
            except Exception as e:
                self.ev("aviso", f"{sym}: erro ao gerir posição ({str(e)[:110]})")

    def enter(self, sym, a, price):
        c = self.c
        stop_dist = c["atr_stop"] * a["atr"]
        if stop_dist <= 0 or price <= 0:
            return False
        eq = self.equity()
        qty = eq * c["risk_per_trade"] / 100 / stop_dist
        qty = min(qty, eq * c["max_position_pct"] / 100 / price, self.cash_free * 0.98 / price)
        m = self.ex.markets[sym]
        min_cost = ((m.get("limits") or {}).get("cost") or {}).get("min") or 10
        if qty * price < max(min_cost * 1.05, 11):
            self.ev("info", f"{sym}: sinal ignorado (valor abaixo do mínimo ou sem saldo livre)")
            return False
        qty, entry = self.buy(sym, qty, price)
        stop, target = entry - stop_dist, entry + c["atr_target"] * a["atr"]
        p = {"qty": qty, "entry": entry, "stop": stop, "init_stop": stop, "target": target,
             "atr": a["atr"], "entry_ms": int(time.time() * 1000), "hh": entry, "stop_id": None}
        if self.mode != "dry" and c["stop_on_exchange"]:
            p["stop_id"] = self.place_stop(sym, qty, stop)
        self.state["positions"][sym] = p
        self.ev("entrada", f"COMPRA {sym} qtd {qty:.6g} @ {entry:.6g} | stop {stop:.6g} | alvo {target:.6g}")
        return True

    def scan(self, t0):
        c, pos = self.c, self.state["positions"]
        if len(pos) >= c["max_open"]:
            return "max_posicoes", 0
        if self.daily_loss_hit():
            self.ev("risco", "Limite de perda diária atingido: sem novas entradas hoje.")
            return "limite_perda_diaria", 0
        tickers = self.ex.fetch_tickers()
        for s, t in tickers.items():
            if t.get("last"):
                self.last_px[s] = float(t["last"])
        rows = universe_rows(self.ex, c, tickers)
        limit = min(1000, max(260, int(c["ema_trend"]) + 60))
        table, scanned, sigs, opened, status = {}, 0, 0, 0, "ok"
        for r in rows:
            if time.time() - t0 > SCAN_BUDGET:
                status = "tempo_esgotado"
                break
            sym = r["sym"]
            try:
                raw = self.ex.fetch_ohlcv(sym, c["timeframe"], limit=limit)
                scanned += 1
                df = add_indicators(pd.DataFrame(raw, columns=["ts", "open", "high", "low", "close", "volume"]), c)
                a = analyze_any(df, c)
                if not a:
                    continue
                table[sym] = {k: a[k] for k in ("p", "rsi", "tr", "vr", "sg")}
                if not a["sg"] or sym in pos:
                    continue
                sigs += 1
                if len(pos) < c["max_open"] and self.enter(sym, a, r["last"]):
                    opened += 1
            except Exception as e:
                self.ev("aviso", f"{sym}: {str(e)[:100]}")
        keep = {k: v for k, v in self.state.get("scan_table", {}).items() if k in {r['sym'] for r in rows}}
        keep.update(table)
        self.state["scan_table"], self.state["scan_ts"] = keep, now_iso()
        self.ev("scan", f"Varredura: {scanned} moedas analisadas, {sigs} sinal(is), {opened} entrada(s).")
        return status, scanned

    # ---- ciclos ----
    def housekeeping(self):
        eq = self.equity()
        if self.state.get("start_equity") is None:
            self.state["start_equity"] = round(eq, 2)
        if self.state.get("day") != today() or self.state.get("day_start_equity") is None:
            self.state["day"], self.state["day_start_equity"] = today(), eq

    def finish(self):
        eq = self.equity()
        self.state["cash_total"] = self.cash_total
        self.state["last_run"] = now_iso()
        self.state["equity_curve"] = (self.state["equity_curve"] + [{"t": now_iso(), "v": round(eq, 2)}])[-1500:]
        self.save()
        return eq

    def run_once(self):
        t0 = time.time()
        self.prepare()
        self.manage_positions()
        self.housekeeping()
        scan_status, scanned = "pulado", 0
        bucket = int(time.time() // self.ex.parse_timeframe(self.c["timeframe"]))
        if not self.c["enabled"]:
            scan_status = "robo_pausado"
        elif bucket != self.state.get("last_scan"):
            self.state["last_scan"] = bucket
            scan_status, scanned = self.scan(t0)
        eq = self.finish()
        h = self.state["history"]
        return {"mode": self.mode, "equity": round(eq, 2), "open_positions": list(self.state["positions"]),
                "scanned": scanned, "scan_status": scan_status, "trades_total": len(h),
                "pnl_total": round(sum(x["pnl"] for x in h), 2), "seconds": round(time.time() - t0, 1)}

    def close_all(self):
        self.prepare()
        syms = list(self.state["positions"])
        ticks = self.tickers_for(syms)
        n = 0
        for s in syms:
            try:
                self.close_pos(s, "MANUAL", ticks.get(s) or self.state["positions"][s]["entry"])
                n += 1
            except Exception as e:
                self.ev("erro", f"{s}: não foi possível fechar ({str(e)[:110]})")
        self.finish()
        return {"closed": n, "left": len(self.state["positions"])}


def run_bot(action):
    cfg = load_cfg()
    mode = cfg["mode"]
    if not acquire_lock(mode):
        return {"skipped": "Já existe uma rodada em andamento. Tente em instantes."}
    try:
        return getattr(Bot(cfg), action)()
    except Exception as e:
        traceback.print_exc()
        add_event(mode, "erro", str(e)[:200])
        raise
    finally:
        release_lock(mode)


# ============================== STATUS ==============================
_WC = {}  # cache curto da carteira (evita excesso de chamadas assinadas)


def public_prices(symbols, cfg, mode):
    symbols = list(symbols)
    if not symbols:
        return {}
    try:
        ex = build_exchange(data_mode(mode), cfg, False)
        t = ex.fetch_tickers(symbols)
        return {s: float(v["last"]) for s, v in t.items() if v.get("last")}
    except Exception:
        traceback.print_exc()
        return {}


def wallet_live(cfg, mode):
    """Saldo e carteira REAIS da conta Binance (testnet/real), lidos direto da API."""
    c = _WC.get(mode)
    if c and time.time() - c[0] < 8:
        return c[1]
    try:
        ex = build_exchange(mode, cfg, True)
        bal = ex.fetch_balance()
        q = cfg["quote"]
        total = bal.get("total") or {}
        held = {a: float(v) for a, v in total.items() if v and float(v) > 0}
        syms = [f"{a}/{q}" for a in held if a != q and f"{a}/{q}" in ex.markets]
        px = {}
        if syms:
            t = ex.fetch_tickers(syms)
            px = {k: float(v["last"]) for k, v in t.items() if v.get("last")}
        hold = []
        for a, amt in held.items():
            val = amt if a == q else amt * px.get(f"{a}/{q}", 0)
            if val >= 0.01:
                hold.append({"asset": a, "amount": amt, "value": round(val, 2)})
        hold.sort(key=lambda h: -h["value"])
        out = {"free": float((bal.get("free") or {}).get(q, 0) or 0), "total": float(total.get(q, 0) or 0),
               "holdings": hold[:12], "account_value": round(sum(h["value"] for h in hold), 2), "t": now_iso()}
    except Exception as e:
        out = {"error": str(e)[:180]}
    _WC[mode] = (time.time(), out)
    return out


def build_status(cfg, mode):
    base = {"mode": mode, "setup_done": cfg["setup_done"],
            "keys": {e: bool(all(get_keys(cfg, e))) for e in ("testnet", "live")},
            "auth": {"configured": auth_configured(), "redis": storage_ok(), "storage": storage_kind()}}
    if not base["auth"]["redis"]:
        base["auth"]["env_seen"] = db_env_names() + redis_env_names()
    if not cfg["setup_done"]:
        return base  # nada de números inventados antes da configuração
    st = kv_get("tb:state:" + mode) or default_state(cfg, mode)
    pos, curve, h = st["positions"], st.get("equity_curve", []), st.get("history", [])
    prices = public_prices(pos.keys(), cfg, mode)
    unreal = sum((prices[s] - p["entry"]) * p["qty"] for s, p in pos.items() if s in prices)
    cash, wallet, holdings, acct, werr = st.get("cash_total", 0.0), st.get("wallet"), [], None, None
    if mode != "dry":
        w = wallet_live(cfg, mode)
        if "error" in w:
            werr = w["error"]
        else:
            cash = w["total"]
            wallet = {"free": round(w["free"], 2), "total": round(w["total"], 2), "t": w["t"]}
            holdings, acct = w["holdings"], w["account_value"]
    equity = cash + sum(p["qty"] * prices.get(s, p["entry"]) for s, p in pos.items())
    start = st.get("start_equity") or (curve[0]["v"] if curve else equity)
    wins = [x["pnl"] for x in h if x["pnl"] > 0]
    losses = [x["pnl"] for x in h if x["pnl"] <= 0]
    gl = abs(sum(losses))
    peak, mdd = 0.0, 0.0
    for p in curve:
        peak = max(peak, p["v"])
        if peak > 0:
            mdd = max(mdd, (peak - p["v"]) / peak * 100)
    base.update({
        "enabled": cfg["enabled"], "timeframe": cfg["timeframe"], "top_n": cfg["top_n"],
        "equity": round(equity, 2), "start_equity": round(start, 2),
        "day_pnl": round(equity - (st.get("day_start_equity") or equity), 2),
        "unrealized": round(unreal, 2), "open_count": len(pos), "open_positions": pos, "prices": prices,
        "trades_total": len(h), "wins": len(wins), "pnl_total": round(sum(x["pnl"] for x in h), 2),
        "profit_factor": round(sum(wins) / gl, 2) if gl else None,
        "avg_win": round(sum(wins) / len(wins), 2) if wins else 0,
        "avg_loss": round(sum(losses) / len(losses), 2) if losses else 0,
        "best": round(max([x["pnl"] for x in h], default=0), 2),
        "worst": round(min([x["pnl"] for x in h], default=0), 2),
        "max_dd": round(mdd, 2),
        "daily_loss_limit": cfg["daily_loss_limit"] / 100, "max_open": cfg["max_open"],
        "wallet": wallet, "holdings": holdings, "account_value": acct, "wallet_error": werr,
        "last_run": st.get("last_run"), "scan_ts": st.get("scan_ts"),
        "equity_curve": curve, "last_trades": h[-60:], "events": st.get("events", [])[-120:],
    })
    return base


# ============================== PAINEL (HTML) ==============================
DASHBOARD_HTML = r"""<!doctype html>
<html lang="pt-BR">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="theme-color" content="#060913">
<title>TRADEBOT · Central de Comando</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&family=JetBrains+Mono:wght@400;500;600&display=swap" rel="stylesheet">
<style>
:root{--bg:#060913;--surface:rgba(255,255,255,.04);--surface-2:rgba(255,255,255,.075);--border:rgba(255,255,255,.085);--border-2:rgba(255,255,255,.18);
--text:#eef1f8;--muted:#98a2b8;--dim:#677089;--brand:#8b7bff;--brand-2:#22d3ee;--up:#34e8ae;--down:#ff6482;--warn:#ffbd4a;--info:#6aa9ff;--state:var(--warn);
--r:18px;--sans:"Inter",ui-sans-serif,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;--mono:"JetBrains Mono",ui-monospace,SFMono-Regular,Menlo,Consolas,monospace}
*{box-sizing:border-box}[hidden]{display:none!important}html{background:var(--bg);color-scheme:dark}
body{margin:0;min-height:100vh;color:var(--text);font:400 14px/1.55 var(--sans);-webkit-font-smoothing:antialiased;font-feature-settings:"cv11","ss01";overflow-x:hidden}
button{font-family:inherit}.num{font-variant-numeric:tabular-nums}
.bg{position:fixed;inset:0;z-index:0;pointer-events:none;overflow:hidden}
.bg i{position:absolute;border-radius:50%;filter:blur(110px);opacity:.5;animation:float 22s ease-in-out infinite alternate}
.bg .b1{width:620px;height:620px;left:-160px;top:-120px;background:radial-gradient(circle,#4a3cff,transparent 70%)}
.bg .b2{width:560px;height:560px;right:-120px;top:18%;background:radial-gradient(circle,#0aa5c4,transparent 70%);animation-delay:-8s;opacity:.34}
.bg .b3{width:520px;height:520px;left:34%;bottom:-260px;background:radial-gradient(circle,#7a2cff,transparent 70%);animation-delay:-14s;opacity:.26}
.bg::after{content:"";position:absolute;inset:0;background-image:radial-gradient(rgba(255,255,255,.07) 1px,transparent 1px);background-size:26px 26px;-webkit-mask-image:radial-gradient(ellipse at 50% 0%,#000,transparent 72%);mask-image:radial-gradient(ellipse at 50% 0%,#000,transparent 72%)}
@keyframes float{to{transform:translate(60px,40px) scale(1.12)}}
.app{position:relative;z-index:1;display:grid;grid-template-columns:92px minmax(0,1fr);min-height:100vh}
.side{position:sticky;top:0;height:100vh;display:flex;flex-direction:column;align-items:center;gap:26px;padding:20px 0;border-right:1px solid var(--border);background:rgba(6,9,19,.55);backdrop-filter:blur(22px)}
.logo{position:relative;width:54px;height:54px;display:grid;place-items:center}
.logo svg{width:42px;height:42px;filter:drop-shadow(0 0 12px var(--state))}
.logo::before{content:"";position:absolute;inset:0;border-radius:18px;border:1px solid var(--border-2);background:linear-gradient(160deg,rgba(255,255,255,.09),rgba(255,255,255,.02))}
.logo::after{content:"";position:absolute;right:-3px;top:-3px;width:11px;height:11px;border-radius:50%;background:var(--state);box-shadow:0 0 0 3px var(--bg),0 0 14px var(--state);animation:pulse 2s infinite}
.eye{fill:var(--state)}.bulb{fill:var(--state)}
@keyframes pulse{50%{opacity:.45}}
.nav{display:flex;flex-direction:column;gap:6px;width:100%;align-items:center}
.nav button{position:relative;width:70px;display:flex;flex-direction:column;align-items:center;gap:5px;padding:11px 0 9px;border-radius:16px;border:0;background:none;color:var(--muted);font-size:10.5px;font-weight:600;letter-spacing:.02em;cursor:pointer;transition:.2s}
.nav button svg{width:22px;height:22px}.nav button:hover{color:var(--text);background:var(--surface)}
.nav button.on{color:#fff;background:linear-gradient(160deg,rgba(139,123,255,.28),rgba(34,211,238,.10));box-shadow:inset 0 0 0 1px rgba(139,123,255,.45),0 10px 28px -14px rgba(139,123,255,.9)}
.main{padding:22px 28px 110px;max-width:1320px;width:100%;margin:0 auto;min-width:0}
.bar{display:flex;flex-wrap:wrap;gap:14px 20px;align-items:flex-end;justify-content:space-between;margin-bottom:18px}
.bar h1{margin:0;font-size:30px;font-weight:700;letter-spacing:-.025em}.bar p{margin:2px 0 0;color:var(--muted);font-size:13.5px}
.bar-r{display:flex;flex-wrap:wrap;gap:8px;align-items:center}
.mlogo{display:none}
.chip{display:inline-flex;align-items:center;gap:7px;padding:6px 12px;border-radius:999px;border:1px solid var(--border);background:var(--surface);font-size:12px;font-weight:600;white-space:nowrap}
.chip .d{width:7px;height:7px;border-radius:50%;background:var(--state);box-shadow:0 0 10px var(--state)}.chip.state{color:var(--state)}
.chip.dry{color:var(--info)}.chip.testnet{color:#c4b5fd;border-color:rgba(196,181,253,.35)}.chip.live{color:var(--down);border-color:rgba(255,100,130,.5);background:rgba(255,100,130,.1)}
.chip.liveok{color:var(--up)}.chip.liveok .d{background:var(--up);box-shadow:0 0 10px var(--up);animation:pulse 1.4s infinite}
.btn{display:inline-flex;align-items:center;gap:8px;font:600 13px var(--sans);padding:9px 14px;border-radius:12px;border:1px solid var(--border);background:var(--surface);color:var(--text);cursor:pointer;transition:.18s;white-space:nowrap}
.btn svg{width:16px;height:16px}.btn:hover{background:var(--surface-2);border-color:var(--border-2);transform:translateY(-1px)}.btn:disabled{opacity:.55;cursor:wait;transform:none}
.btn.primary{background:linear-gradient(135deg,#8b7bff,#5b8cff);border-color:transparent;color:#fff;box-shadow:0 10px 26px -12px rgba(120,110,255,.95)}.btn.primary:hover{filter:brightness(1.1)}
.btn.danger{color:var(--down);border-color:rgba(255,100,130,.35);background:rgba(255,100,130,.07)}.btn.good{color:var(--up);border-color:rgba(52,232,174,.4);background:rgba(52,232,174,.08)}
.btn.sm{padding:6px 10px;font-size:12px;border-radius:10px}
.tape{overflow:hidden;border:1px solid var(--border);border-radius:14px;background:var(--surface);margin-bottom:16px;-webkit-mask-image:linear-gradient(90deg,transparent,#000 5%,#000 95%,transparent);mask-image:linear-gradient(90deg,transparent,#000 5%,#000 95%,transparent)}
.track{display:inline-flex;gap:30px;padding:10px 0;white-space:nowrap;animation:tape 110s linear infinite}.tape:hover .track{animation-play-state:paused}
@keyframes tape{to{transform:translateX(-50%)}}
.ti{display:inline-flex;gap:8px;align-items:baseline;font-size:12.5px}.ti b{font-weight:700}.ti span{color:var(--muted)}
.up{color:var(--up)}.dn{color:var(--down)}.mu{color:var(--muted)}.wr{color:var(--warn)}.vi{color:#c4b5fd}
.banner{display:flex;gap:12px;align-items:flex-start;padding:12px 16px;border-radius:14px;margin-bottom:12px;font-size:13px;border:1px solid;line-height:1.5}
.banner svg{width:18px;height:18px;flex:none;margin-top:1px}.banner.warn{color:var(--warn);border-color:rgba(255,189,74,.35);background:rgba(255,189,74,.07)}
.banner.danger{color:#ff8fa5;border-color:rgba(255,100,130,.5);background:rgba(255,100,130,.1);font-weight:600}.banner.info{color:#c4b5fd;border-color:rgba(196,181,253,.3);background:rgba(139,123,255,.08)}
.banner b{color:#fff}
.card{position:relative;background:linear-gradient(180deg,rgba(255,255,255,.058),rgba(255,255,255,.022));border:1px solid var(--border);border-radius:var(--r);padding:20px;box-shadow:inset 0 1px 0 rgba(255,255,255,.06),0 28px 50px -30px rgba(0,0,0,.9);backdrop-filter:blur(16px);min-width:0}
.card.glow::before{content:"";position:absolute;inset:-1px;border-radius:inherit;padding:1px;background:linear-gradient(135deg,rgba(139,123,255,.7),transparent 38%,rgba(34,211,238,.45));-webkit-mask:linear-gradient(#000 0 0) content-box,linear-gradient(#000 0 0);-webkit-mask-composite:xor;mask:linear-gradient(#000 0 0) content-box exclude,linear-gradient(#000 0 0);pointer-events:none}
.eyebrow{font-size:11px;font-weight:700;letter-spacing:.1em;text-transform:uppercase;color:var(--dim);display:flex;align-items:center;gap:8px;margin-bottom:10px}
.eyebrow svg{width:15px;height:15px;color:var(--brand)}.eyebrow .sp{flex:1}
.g{display:grid;gap:16px;margin-bottom:16px}.g>*{margin:0}.g-hero{grid-template-columns:minmax(0,2.15fr) minmax(0,1fr)}.g-4{grid-template-columns:repeat(4,minmax(0,1fr))}
.g-2{grid-template-columns:repeat(2,minmax(0,1fr))}.g-pos{grid-template-columns:minmax(0,2fr) minmax(0,1fr)}.col{display:flex;flex-direction:column;gap:16px}
.hero-num{font-size:clamp(40px,6.2vw,64px);font-weight:700;letter-spacing:-.04em;line-height:1.05}.hero-num small{font-size:.3em;color:var(--dim);letter-spacing:.06em;margin-left:10px;font-weight:600}
.row{display:flex;flex-wrap:wrap;gap:10px;align-items:center}.pill{display:inline-flex;align-items:center;gap:6px;padding:4px 11px;border-radius:999px;font-size:12.5px;font-weight:600;background:var(--surface);border:1px solid var(--border)}
.pill.up{background:rgba(52,232,174,.1);border-color:rgba(52,232,174,.3)}.pill.dn{background:rgba(255,100,130,.1);border-color:rgba(255,100,130,.3)}
.seg{display:inline-flex;padding:3px;border-radius:11px;background:rgba(0,0,0,.3);border:1px solid var(--border)}.seg button{border:0;background:none;color:var(--muted);font-size:12px;font-weight:600;padding:5px 11px;border-radius:8px;cursor:pointer}.seg button.on{background:var(--surface-2);color:#fff}
.chartwrap{position:relative;margin-top:14px;height:270px}.chartwrap svg{display:block;width:100%;height:100%}
.tip{position:absolute;pointer-events:none;background:rgba(12,16,32,.94);border:1px solid var(--border-2);border-radius:12px;padding:8px 11px;font-size:12px;min-width:132px;transform:translate(-50%,-110%);box-shadow:0 14px 34px -10px #000;opacity:0;transition:opacity .12s}.tip b{display:block;font-size:14px}
.stat .v{font-size:26px;font-weight:700;letter-spacing:-.02em;margin-top:2px}.stat .s{color:var(--muted);font-size:12.5px;margin-top:2px}.stat{display:flex;justify-content:space-between;gap:10px}
.bar-track{height:8px;border-radius:99px;background:rgba(255,255,255,.07);overflow:hidden;margin-top:10px}.bar-track i{display:block;height:100%;border-radius:99px;background:linear-gradient(90deg,var(--up),var(--warn) 60%,var(--down));transition:width .8s}
.prow{display:grid;grid-template-columns:minmax(150px,1.1fr) minmax(170px,1.6fr) minmax(110px,.9fr);gap:16px;align-items:center;padding:14px 0;border-top:1px solid var(--border)}.prow:first-of-type{border-top:0}
.coin{display:flex;align-items:center;gap:12px;min-width:0}.badge{width:38px;height:38px;border-radius:12px;display:grid;place-items:center;font-weight:800;font-size:12px;flex:none}
.coin b{display:block;font-size:14.5px}.coin span{color:var(--muted);font-size:12px}
.meter{position:relative;height:8px;border-radius:99px;background:linear-gradient(90deg,rgba(255,100,130,.55),rgba(255,255,255,.1) 50%,rgba(52,232,174,.55));margin:14px 0 8px}
.meter .en{position:absolute;top:-4px;width:2px;height:16px;background:rgba(255,255,255,.7);border-radius:2px}
.meter .nw{position:absolute;top:-5px;width:18px;height:18px;border-radius:50%;background:#fff;border:3px solid var(--brand);box-shadow:0 0 16px var(--brand);transform:translateX(-50%)}
.scale{display:flex;justify-content:space-between;font-size:11px;color:var(--muted)}
.r{text-align:right}.pnl{font-size:17px;font-weight:700}
.tbl{width:100%;border-collapse:collapse;font-size:13px}.tbl th{position:sticky;top:0;background:#0d1224;z-index:1;color:var(--dim);font-size:10.5px;font-weight:700;letter-spacing:.08em;text-transform:uppercase;padding:10px 12px;text-align:right;white-space:nowrap;cursor:pointer;border-bottom:1px solid var(--border)}
.tbl td{padding:10px 12px;text-align:right;white-space:nowrap;border-bottom:1px solid rgba(255,255,255,.045)}.tbl th:nth-child(2),.tbl td:nth-child(2),.tbl.left th:first-child,.tbl.left td:first-child{text-align:left}
.tbl tbody tr:hover td{background:rgba(255,255,255,.03)}.tbl tr.sig td{background:rgba(52,232,174,.07)}.tbl tr.opn td{background:rgba(139,123,255,.1)}
.scroll{overflow:auto;max-height:560px;border-radius:12px}.scroll.sm{max-height:360px}
.tl{display:flex;flex-direction:column}.tli{display:grid;grid-template-columns:30px 1fr auto;gap:12px;padding:9px 0;align-items:start;border-bottom:1px solid rgba(255,255,255,.04);font-size:13px}.tli:last-child{border:0}
.tdot{width:28px;height:28px;border-radius:9px;display:grid;place-items:center;background:var(--surface-2)}.tdot svg{width:15px;height:15px}.tli small{color:var(--dim);font-size:11.5px;white-space:nowrap}
.k-entrada{color:var(--up)}.k-saida{color:var(--info)}.k-erro,.k-risco{color:var(--down)}.k-aviso{color:var(--warn)}.k-trailing{color:#c4b5fd}.k-sistema{color:var(--brand-2)}.k-scan,.k-info{color:var(--muted)}
.empty{color:var(--muted);padding:26px 8px;text-align:center;font-size:13.5px}.empty svg{width:34px;height:34px;opacity:.5;display:block;margin:0 auto 8px}
.donut{display:flex;align-items:center;gap:20px;flex-wrap:wrap}.donut svg{width:150px;height:150px;flex:none}.leg{flex:1;min-width:140px;display:flex;flex-direction:column;gap:8px;font-size:12.5px}.leg div{display:flex;align-items:center;gap:8px}.leg i{width:9px;height:9px;border-radius:3px}.leg b{margin-left:auto}
.hm{display:grid;grid-template-columns:repeat(auto-fill,minmax(112px,1fr));grid-auto-rows:84px;gap:6px}.hmt{position:relative;border-radius:12px;padding:10px 11px;display:flex;flex-direction:column;justify-content:space-between;overflow:hidden;transition:.15s;border:1px solid rgba(255,255,255,.06)}
.hmt:hover{transform:scale(1.04);z-index:2;box-shadow:0 12px 30px -8px #000}.hmt b{font-size:14px}.hmt span{font-size:12px;font-weight:600}.hmt small{font-size:10.5px;opacity:.75}.hmt.big{grid-column:span 2;grid-row:span 2}.hmt.big b{font-size:20px}.hmt.sg{outline:2px solid var(--brand);outline-offset:-2px}
.hmt.po::after{content:"";position:absolute;right:9px;top:9px;width:8px;height:8px;border-radius:50%;background:#fff;box-shadow:0 0 10px #fff}
.chips{display:flex;gap:8px;flex-wrap:wrap;margin-bottom:14px}.fchip{padding:6px 12px;border-radius:999px;border:1px solid var(--border);background:var(--surface);color:var(--muted);font-size:12px;font-weight:600;cursor:pointer}.fchip.on{color:#fff;border-color:var(--brand);background:rgba(139,123,255,.2)}
.in{width:100%;background:rgba(0,0,0,.3);border:1px solid var(--border);border-radius:12px;padding:10px 12px;color:var(--text);font:500 14px var(--sans);transition:.15s}.in:focus{outline:none;border-color:var(--brand);box-shadow:0 0 0 4px rgba(139,123,255,.2)}select.in{appearance:auto}
label.f{display:flex;flex-direction:column;gap:6px;font-size:12px;font-weight:600;color:var(--muted)}label.f .h{font-weight:400;color:var(--dim);font-size:11.5px}
.fg{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:16px}
.sw{display:flex;gap:12px;align-items:flex-start;border:1px solid var(--border);border-radius:14px;padding:12px 14px;cursor:pointer;background:var(--surface)}.sw input{margin-top:3px;accent-color:var(--brand);width:16px;height:16px}.sw b{display:block;font-size:13px}.sw span{color:var(--muted);font-size:12px}
.modes{display:grid;grid-template-columns:repeat(auto-fit,minmax(230px,1fr));gap:14px}.mode{border:1px solid var(--border);border-radius:16px;padding:16px;cursor:pointer;background:var(--surface);transition:.18s}.mode:hover{border-color:var(--border-2);transform:translateY(-2px)}
.mode .mi{width:38px;height:38px;border-radius:12px;display:grid;place-items:center;margin-bottom:12px;background:var(--surface-2)}.mode .mi svg{width:20px;height:20px}.mode b{display:block;font-size:14.5px;margin-bottom:3px}.mode span{color:var(--muted);font-size:12.5px;line-height:1.45}
.mode.on{border-color:var(--brand);background:rgba(139,123,255,.12);box-shadow:0 0 0 1px var(--brand),0 18px 40px -22px var(--brand)}.mode.live.on{border-color:var(--down);background:rgba(255,100,130,.1);box-shadow:0 0 0 1px var(--down),0 18px 40px -22px var(--down)}
.sec{display:flex;gap:14px;align-items:center;margin-bottom:16px}.sec .si{width:38px;height:38px;border-radius:12px;display:grid;place-items:center;background:linear-gradient(160deg,rgba(139,123,255,.3),rgba(34,211,238,.12));color:#fff;flex:none}.sec .si svg{width:19px;height:19px}.sec h3{margin:0;font-size:16px;font-weight:700}.sec p{margin:0;color:var(--muted);font-size:12.5px}
.result{margin-top:12px;font-size:12.5px;border-radius:12px;padding:11px 13px;background:rgba(0,0,0,.28);border:1px solid var(--border);white-space:pre-wrap;line-height:1.6}.result.ok{border-color:rgba(52,232,174,.4);color:var(--up)}.result.bad{border-color:rgba(255,100,130,.45);color:#ff8fa5}
.url{font:500 12.5px var(--mono);word-break:break-all;background:rgba(0,0,0,.35);border:1px solid var(--border);border-radius:12px;padding:12px 14px;color:var(--brand-2)}
.steps{color:var(--muted);font-size:13px;line-height:1.7}.steps b{color:var(--text)}.acts{display:flex;flex-wrap:wrap;gap:10px;margin-top:14px}
.savebar{position:fixed;left:92px;right:0;bottom:0;z-index:30;display:flex;justify-content:center;padding:14px 20px calc(14px + env(safe-area-inset-bottom));background:linear-gradient(180deg,transparent,rgba(6,9,19,.92) 40%);pointer-events:none}
.savebar>div{pointer-events:auto;display:flex;gap:14px;align-items:center;padding:10px 12px 10px 18px;border-radius:16px;border:1px solid var(--border-2);background:rgba(16,21,40,.9);backdrop-filter:blur(20px);box-shadow:0 20px 50px -14px #000}
.chk{display:grid;gap:10px}.chk div{display:flex;gap:12px;align-items:center;font-size:13.5px}.chk .ci{width:24px;height:24px;border-radius:8px;display:grid;place-items:center;flex:none}.chk .ci svg{width:14px;height:14px}.chk .ok{background:rgba(52,232,174,.15);color:var(--up)}.chk .no{background:rgba(255,100,130,.14);color:var(--down)}.chk .na{background:var(--surface-2);color:var(--muted)}.chk small{color:var(--muted);display:block;font-size:12px}
.rule{display:grid;grid-template-columns:minmax(0,1fr) 172px minmax(0,1fr) 40px;gap:10px;align-items:start;padding:12px;border:1px solid var(--border);border-radius:14px;background:rgba(0,0,0,.22)}
.rule .in{padding:8px 10px;font-size:13px}.opd{display:flex;flex-direction:column;gap:8px;min-width:0}
.pp{display:flex;gap:8px;flex-wrap:wrap}.pp label{display:flex;flex-direction:column;gap:3px;font-size:10.5px;font-weight:700;color:var(--dim);width:92px;text-transform:uppercase;letter-spacing:.05em}
.lg{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:12px}.conn{margin:5px 0 5px 10px;font-size:10.5px;font-weight:800;letter-spacing:.14em;color:var(--brand)}
.tmpls{display:grid;grid-template-columns:repeat(auto-fit,minmax(215px,1fr));gap:10px;margin-bottom:20px}
.tmpl{text-align:left;padding:12px 14px;border:1px solid var(--border);border-radius:14px;background:var(--surface);cursor:pointer;color:var(--text);transition:.15s;font-family:inherit}.tmpl:hover{border-color:var(--brand);transform:translateY(-1px)}.tmpl b{display:block;font-size:13px;margin-bottom:3px}.tmpl span{color:var(--muted);font-size:11.5px;line-height:1.45;display:block}
.bt{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px;margin:14px 0}.bt .card{padding:14px 16px}.bt .v{font-size:22px;font-weight:700;letter-spacing:-.02em}
#toast{position:fixed;left:50%;bottom:28px;transform:translateX(-50%) translateY(30px);opacity:0;z-index:80;background:rgba(16,21,40,.96);border:1px solid var(--border-2);padding:12px 18px;border-radius:14px;font-size:13.5px;transition:.3s;max-width:92vw;pointer-events:none;box-shadow:0 20px 50px -14px #000;backdrop-filter:blur(14px)}#toast.show{opacity:1;transform:translateX(-50%) translateY(0)}#toast.bad{border-color:var(--down);color:#ff8fa5}
.skel{background:linear-gradient(90deg,rgba(255,255,255,.04),rgba(255,255,255,.09),rgba(255,255,255,.04));background-size:200% 100%;animation:sh 1.4s infinite;border-radius:10px;min-height:18px}@keyframes sh{to{background-position:-200% 0}}
.splash{position:fixed;inset:0;z-index:70;display:grid;place-items:center;background:var(--bg)}.splash svg{width:76px;height:76px;animation:pulse 1.4s infinite}
.wiz{position:fixed;inset:0;z-index:60;overflow:auto;background:transparent;display:flex;justify-content:center;padding:34px 18px}.wbox{width:100%;max-width:760px;margin:auto}
.wh{display:flex;align-items:center;gap:14px;margin-bottom:22px}.wh svg{width:46px;height:46px;filter:drop-shadow(0 0 12px var(--state))}.wh h1{margin:0;font-size:24px;letter-spacing:-.02em}.wh p{margin:0;color:var(--muted);font-size:13px}
.stepper{display:flex;gap:8px;margin-bottom:22px}.stepper i{flex:1;height:5px;border-radius:9px;background:rgba(255,255,255,.1)}.stepper i.on{background:linear-gradient(90deg,var(--brand),var(--brand-2))}
.wbox h2{margin:0 0 6px;font-size:21px;letter-spacing:-.02em}.wbox .lead{color:var(--muted);margin:0 0 20px;font-size:14px}.wnav{display:flex;justify-content:space-between;gap:10px;margin-top:22px}
@media (max-width:1100px){.g-hero,.g-pos{grid-template-columns:1fr}.g-4{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media (max-width:860px){.rule{grid-template-columns:1fr}.app{grid-template-columns:1fr}.side{position:fixed;top:auto;bottom:0;left:0;right:0;height:auto;flex-direction:row;justify-content:center;padding:6px 8px calc(6px + env(safe-area-inset-bottom));border-right:0;border-top:1px solid var(--border);z-index:40;gap:0;background:rgba(6,9,19,.88)}
.side .logo{display:none}.nav{flex-direction:row;justify-content:space-around}.nav button{width:auto;flex:1;padding:8px 0 6px}.main{padding:16px 14px 120px}.bar h1{font-size:24px}.mlogo{display:block}.mlogo svg{width:34px;height:34px}.savebar{left:0;bottom:62px}
.prow{grid-template-columns:1fr;gap:10px}.prow .r{text-align:left}.g-2{grid-template-columns:1fr}.hm{grid-template-columns:repeat(auto-fill,minmax(92px,1fr))}.chartwrap{height:220px}}
@media (max-width:520px){.g-4{grid-template-columns:1fr 1fr;gap:12px}.card{padding:16px}.stat .v{font-size:22px}}
@media (prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
</style>
</head>
<body>
<div class="bg"><i class="b1"></i><i class="b2"></i><i class="b3"></i></div>
<svg width="0" height="0" style="position:absolute" aria-hidden="true"><defs><linearGradient id="lg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#9b8cff"/><stop offset="1" stop-color="#22d3ee"/></linearGradient></defs>
<symbol id="bot" viewBox="0 0 48 48"><rect x="7" y="14" width="34" height="26" rx="9" fill="rgba(255,255,255,.05)" stroke="url(#lg)" stroke-width="2.2"/><path d="M24 14V8" stroke="url(#lg)" stroke-width="2.2" stroke-linecap="round"/><circle class="bulb" cx="24" cy="6" r="2.6"/>
<rect class="eye" x="14" y="23" width="7" height="8" rx="3"/><rect class="eye" x="27" y="23" width="7" height="8" rx="3"/><path d="M3 25v6M45 25v6" stroke="url(#lg)" stroke-width="2.2" stroke-linecap="round"/><path d="M19 35.5h10" stroke="url(#lg)" stroke-width="2" stroke-linecap="round"/></symbol></svg>

<div class="splash" id="splash"><svg><use href="#bot"/></svg></div>
<div class="wiz" id="wizard" hidden></div>

<div class="app" id="app" hidden>
  <aside class="side">
    <div class="logo"><svg><use href="#bot"/></svg></div>
    <nav class="nav" id="nav"></nav>
  </aside>
  <main class="main">
    <header class="bar">
      <div class="row" style="gap:14px;flex-wrap:nowrap"><span class="mlogo"><svg><use href="#bot"/></svg></span><div><h1 id="ptitle">Painel</h1><p id="psub"></p></div></div>
      <div class="bar-r">
        <span class="chip" id="mode"></span><span class="chip state" id="alive"><i class="d"></i><span id="alive_t">--</span></span><span class="chip liveok" id="live" hidden><i class="d"></i><span id="live_t"></span></span>
        <button class="btn sm" id="refresh"></button><button class="btn primary sm" id="runnow" hidden></button><button class="btn sm" id="auto" hidden></button>
      </div>
    </header>
    <div class="tape" id="tape" hidden></div>
    <div id="banners"></div>

    <section id="p-painel">
      <div id="ready"></div>
      <div class="g g-hero">
        <div class="card glow">
          <div class="eyebrow" id="eqlabel">Patrimônio do robô</div>
          <div class="hero-num num"><span id="eq">0,00</span><small>USDT</small></div>
          <div class="row" style="margin-top:12px" id="eqmeta"></div>
          <div class="row" style="justify-content:space-between;margin-top:16px"><span class="mu" style="font-size:12px" id="updated"></span><div class="seg" id="range"><button data-r="1h">1H</button><button data-r="1d" class="on">24H</button><button data-r="7d">7D</button><button data-r="all">Tudo</button></div></div>
          <div class="chartwrap" id="chart"></div>
        </div>
        <div class="col">
          <div class="card" id="cday"></div>
          <div class="card" id="crisk"></div>
          <div class="card" id="cexp"></div>
        </div>
      </div>
      <div class="g g-4" id="kpis"></div>
      <div class="g g-pos">
        <div class="card"><div class="eyebrow" id="ptitle2"></div><div id="positions"></div></div>
        <div class="card"><div class="eyebrow"><span id="ic_pie"></span>Exposição</div><div class="donut" id="donut"></div></div>
      </div>
      <div class="g g-2">
        <div class="card"><div class="eyebrow"><span id="ic_act"></span>Atividade recente</div><div class="tl" id="recent"></div></div>
        <div class="card"><div class="eyebrow"><span id="ic_trd"></span>Operações fechadas</div><div class="scroll sm" id="trades"></div></div>
      </div>
      <div class="card" id="wallet" hidden></div>
    </section>

    <section id="p-mercado" hidden>
      <div class="card" style="margin-bottom:16px"><div class="eyebrow"><span id="ic_heat"></span>Mapa de calor · variação 24h <span class="sp"></span><span class="mu" style="text-transform:none;letter-spacing:0;font-weight:500" id="mmeta"></span></div><div class="hm" id="heat"></div></div>
      <div class="card"><div class="row" style="margin-bottom:14px"><input class="in" id="mq" placeholder="Buscar moeda (ex: BTC)" style="max-width:260px"><label class="sw" style="padding:8px 12px;align-items:center"><input type="checkbox" id="onlysig" style="margin:0"><span style="color:var(--text)">Só sinais de entrada</span></label></div><div class="scroll" id="market"></div></div>
    </section>

    <section id="p-log" hidden><div class="card"><div class="chips" id="logf"></div><div class="tl" id="events"></div></div></section>
    <section id="p-config" hidden><div id="cfg"></div></section>
  </main>
</div>
<div class="savebar" id="savebar" hidden><div><span class="mu" style="font-size:13px">Alterações só valem depois de salvar.</span><button class="btn primary" id="savecfg"></button></div></div>
<div id="toast"></div>
<script>
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
let adminPw = '', isAdmin = false, tab = 'painel', S = null, M = null, CFG = null, lastOk = 0, auto = false, running = false;
let selMode = 'dry', sortK = 'rank', sortD = 1, range = '1d', logF = 'all', booted = false;
const W = {step: 0, mode: 'testnet', cash: 1000, preset: 'equilibrado', confirm: '', tested: {}, res: {}, cron: ''};
try { adminPw = localStorage.getItem('bot_admin') || ''; auto = localStorage.getItem('bot_auto') === '1'; } catch (e) {}

const IC = {
  grid: '<rect x="3" y="3" width="7" height="9" rx="2"/><rect x="14" y="3" width="7" height="5" rx="2"/><rect x="14" y="12" width="7" height="9" rx="2"/><rect x="3" y="16" width="7" height="5" rx="2"/>',
  candle: '<path d="M7 3v3M7 18v3M17 7v3M17 20v1"/><rect x="5" y="6" width="4" height="12" rx="1.2"/><rect x="15" y="10" width="4" height="10" rx="1.2"/>',
  term: '<rect x="2.5" y="3.5" width="19" height="17" rx="3.5"/><path d="M6.5 9l3.5 3-3.5 3M13 15.5h4.5"/>',
  sliders: '<path d="M4 7h9M17 7h3M4 17h3M11 17h9"/><circle cx="15" cy="7" r="2"/><circle cx="9" cy="17" r="2"/>',
  wallet: '<path d="M4 8a2 2 0 0 1 2-2h11v2.5"/><rect x="3" y="8" width="18" height="12" rx="3"/><path d="M16.5 14h.01"/>',
  play: '<path d="M8 5l11 7-11 7z"/>', pause: '<path d="M9 5v14M15 5v14"/>', refresh: '<path d="M20 12a8 8 0 1 1-2.6-5.9M20 4v5h-5"/>',
  bolt: '<path d="M13 3L5 14h6l-1 7 8-11h-6z"/>', shield: '<path d="M12 3l8 3v6c0 4.5-3.2 7.6-8 9-4.8-1.4-8-4.5-8-9V6z"/>',
  check: '<path d="M5 12.5l4.5 4.5L19 7.5"/>', x: '<path d="M6 6l12 12M18 6L6 18"/>', alert: '<path d="M12 4l9.5 16h-19z"/><path d="M12 10v4.5M12 17.5h.01"/>',
  copy: '<rect x="8" y="8" width="12" height="12" rx="2.5"/><path d="M16 8V6a2 2 0 0 0-2-2H6a2 2 0 0 0-2 2v8a2 2 0 0 0 2 2h2"/>',
  pie: '<path d="M12 3a9 9 0 1 0 9 9h-9z"/><path d="M15 3.5A9 9 0 0 1 20.5 9H15z"/>', activity: '<path d="M3 12h4l3-8 4 16 3-8h4"/>',
  list: '<path d="M8 6h13M8 12h13M8 18h13M3.5 6h.01M3.5 12h.01M3.5 18h.01"/>', flame: '<path d="M12 3c1 3 5 5 5 10a5 5 0 0 1-10 0c0-2 1-3 2-4 .5 1.5 1 2 2 2 0-3-1-5 1-8z"/>',
  key: '<circle cx="8" cy="15" r="4"/><path d="M11 12l9-9M16 7l3 3"/>', server: '<rect x="3" y="4" width="18" height="7" rx="2"/><rect x="3" y="13" width="18" height="7" rx="2"/><path d="M7 7.5h.01M7 16.5h.01"/>',
  lock: '<rect x="4" y="10" width="16" height="11" rx="3"/><path d="M8 10V7a4 4 0 0 1 8 0v3"/>', trend: '<path d="M3 17l6-6 4 4 8-9M15 6h6v6"/>',
  target: '<circle cx="12" cy="12" r="9"/><circle cx="12" cy="12" r="5"/><circle cx="12" cy="12" r="1"/>', cpu: '<rect x="5" y="8" width="14" height="11" rx="3"/><path d="M12 8V4M9 13h.01M15 13h.01M9.5 16.5h5"/>',
  flask: '<path d="M9 3h6M10 3v6l-5.5 9.5A2 2 0 0 0 6.2 21h11.6a2 2 0 0 0 1.7-2.5L14 9V3"/><path d="M7.5 15h9"/>', info: '<circle cx="12" cy="12" r="9"/><path d="M12 11v5M12 8h.01"/>',
  clock: '<circle cx="12" cy="12" r="9"/><path d="M12 7v5l3 2"/>', plus: '<path d="M12 5v14M5 12h14"/>', arrow: '<path d="M5 12h14M13 6l6 6-6 6"/>', back: '<path d="M19 12H5M11 6l-6 6 6 6"/>'
};
const ic = (n, c) => `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"${c ? ' class="' + c + '"' : ''}>${IC[n] || ''}</svg>`;
const money = n => (n < 0 ? '-' : '') + Math.abs(n).toLocaleString('pt-BR', {minimumFractionDigits: 2, maximumFractionDigits: 2});
const signed = n => (n > 0 ? '+' : '') + money(n);
const cls = n => n > 0 ? 'up' : (n < 0 ? 'dn' : '');
const pct = n => (n >= 0 ? '+' : '') + n.toFixed(2).replace('.', ',') + '%';
const price = n => { const d = n >= 100 ? 2 : n >= 1 ? 4 : n >= 0.01 ? 5 : 8; return Number(n).toLocaleString('pt-BR', {minimumFractionDigits: 2, maximumFractionDigits: d}); };
const hhmm = t => t.toLocaleTimeString('pt-BR', {hour: '2-digit', minute: '2-digit'});
const ddmm = t => t.toLocaleDateString('pt-BR', {day: '2-digit', month: '2-digit'});
const stamp = iso => { const d = new Date(iso); return ddmm(d) + ' ' + hhmm(d); };
const vol = n => n >= 1e9 ? (n / 1e9).toFixed(2) + ' B' : n >= 1e6 ? (n / 1e6).toFixed(1) + ' M' : n >= 1e3 ? (n / 1e3).toFixed(0) + ' K' : n.toFixed(0);
const MODE_NAME = {dry: 'Simulação', testnet: 'Conta teste', live: 'Conta real'}, MODE_ICON = {dry: 'cpu', testnet: 'flask', live: 'bolt'};
const hue = s => { let h = 0; for (const c of s) h = (h * 31 + c.charCodeAt(0)) % 360; return h; };
const badge = b => { const h = hue(b); return `<div class="badge" style="background:hsl(${h} 70% 55% / .16);color:hsl(${h} 90% 74%)">${esc(b.slice(0, 4))}</div>`; };
const PRESETS = {
  conservador: {risk_per_trade: 0.5, max_open: 3, atr_stop: 1.5, atr_target: 3, vol_ratio: 1.6, rsi_entry: 42, trailing: true, daily_loss_limit: 2, max_position_pct: 15},
  equilibrado: {risk_per_trade: 1, max_open: 5, atr_stop: 1.5, atr_target: 3, vol_ratio: 1.3, rsi_entry: 45, trailing: false, daily_loss_limit: 3, max_position_pct: 20},
  agressivo: {risk_per_trade: 1.5, max_open: 8, atr_stop: 1.2, atr_target: 2.4, vol_ratio: 1.1, rsi_entry: 50, trailing: true, daily_loss_limit: 5, max_position_pct: 20}
};
const PDESC = {conservador: '0,5% de risco por operação · até 3 posições · stop móvel ligado · pausa em −2% no dia', equilibrado: '1% de risco por operação · até 5 posições · pausa em −3% no dia', agressivo: '1,5% de risco por operação · até 8 posições · stop móvel · pausa em −5% no dia'};

async function api(path, body) {
  const o = {headers: {'Content-Type': 'application/json'}};
  if (adminPw) o.headers.Authorization = 'Bearer ' + adminPw;
  if (body !== undefined) { o.method = 'POST'; o.body = JSON.stringify(body); }
  try { const r = await fetch(path, o); let d = {}; try { d = await r.json(); } catch (e) {} return {ok: r.ok, status: r.status, data: d}; }
  catch (e) { return {ok: false, status: 0, data: {error: 'Sem conexão com o servidor'}}; }
}
let tt = null;
function toast(msg, bad) { const t = $('toast'); t.textContent = msg; t.className = 'show' + (bad ? ' bad' : ''); clearTimeout(tt); tt = setTimeout(() => t.className = '', 4800); }
const setState = c => document.documentElement.style.setProperty('--state', c);
function countTo(el, to, fmt) {
  const from = typeof el._v === 'number' ? el._v : 0; el._v = to; const t0 = performance.now();
  (function f(t) { const k = Math.min(1, (t - t0) / 900), e = 1 - Math.pow(1 - k, 4); el.textContent = fmt(from + (to - from) * e); if (k < 1) requestAnimationFrame(f); })(t0);
}

/* ---------- navegação ---------- */
const PAGES = {painel: ['Painel', 'grid', 'Painel'], mercado: ['Mercado', 'candle', 'Mercado'], log: ['Log ao vivo', 'term', 'Log'], config: ['Configurações', 'sliders', 'Ajustes']};
$('nav').innerHTML = Object.keys(PAGES).map(k => `<button data-t="${k}">${ic(PAGES[k][1])}<span>${PAGES[k][2]}</span></button>`).join('');
$('nav').querySelectorAll('button').forEach(b => b.onclick = () => setTab(b.dataset.t));
function setTab(t) {
  tab = t;
  $('nav').querySelectorAll('button').forEach(b => b.classList.toggle('on', b.dataset.t === t));
  Object.keys(PAGES).forEach(k => $('p-' + k).hidden = k !== t);
  $('ptitle').textContent = PAGES[t][0];
  $('psub').textContent = {painel: S && S.setup_done ? `${MODE_NAME[S.mode]} · candles de ${S.timeframe} · top ${S.top_n} moedas` : '',
    mercado: 'Maiores moedas por volume e os sinais do robô', log: 'Tudo o que o robô está fazendo, em ordem', config: 'Conta, chaves da Binance, estratégia e risco'}[t];
  $('savebar').hidden = !(t === 'config' && isAdmin && CFG);
  if (t === 'mercado') loadMarket();
  if (t === 'config') loadConfigTab();
  try { history.replaceState(null, '', '#' + t); } catch (e) {}
}
$('refresh').innerHTML = ic('refresh') + 'Atualizar'; $('runnow').innerHTML = ic('bolt') + 'Rodar agora';
$('ic_pie').innerHTML = ic('pie'); $('ic_act').innerHTML = ic('activity'); $('ic_trd').innerHTML = ic('list'); $('ic_heat').innerHTML = ic('flame');
$('savecfg').innerHTML = ic('check') + 'Salvar configurações';
document.querySelectorAll('#range button').forEach(b => b.onclick = () => { range = b.dataset.r; document.querySelectorAll('#range button').forEach(x => x.classList.toggle('on', x === b)); drawChart(); });

setInterval(() => { if (lastOk) { const s = Math.round((Date.now() - lastOk) / 1000); $('live').hidden = false; $('live_t').textContent = 'Ao vivo · ' + (s < 2 ? 'agora' : 'há ' + s + 's'); } }, 1000);

/* ---------- dados ---------- */
async function loadStatus() {
  const r = await api('/api/status');
  if (!r.ok) { if (!S) showFatal(); $('live_t').textContent = 'sem conexão'; return false; }
  S = r.data; lastOk = Date.now(); route(); return true;
}
function showFatal() { $('splash').innerHTML = '<div style="text-align:center"><svg style="width:76px;height:76px;margin-bottom:14px"><use href="#bot"/></svg><div class="mu">Não consegui falar com o servidor.</div><div class="acts" style="justify-content:center"><button class="btn primary" onclick="location.reload()">Tentar de novo</button></div></div>'; }
function route() {
  if (!S) return;
  $('splash').hidden = true;
  if (!S.setup_done) { $('app').hidden = true; $('wizard').hidden = false; $('savebar').hidden = true; if (!W.open) { W.open = true; W.step = S.auth.redis ? (S.auth.configured && isAdmin ? 2 : 1) : 0; } renderWizard(); return; }
  W.open = false; $('wizard').hidden = true; $('app').hidden = false;
  if (!booted) { booted = true; const t = (location.hash || '#painel').slice(1); setTab(PAGES[t] ? t : 'painel'); }
  renderStatus();
}

/* ---------- painel ---------- */
function renderStatus() {
  const d = S, m = $('mode');
  m.className = 'chip ' + d.mode; m.innerHTML = ic(MODE_ICON[d.mode]).replace('<svg', '<svg style="width:14px;height:14px"') + MODE_NAME[d.mode];
  let st = 'Aguardando 1ª rodada', color = '#ffbd4a', ago = '', age = null;
  if (d.last_run) { age = Math.round((Date.now() - new Date(d.last_run).getTime()) / 60000); ago = ' · última rodada há ' + (age >= 120 ? Math.round(age / 60) + ' h' : age + ' min'); if (age <= 35) { st = 'Online'; color = '#34e8ae'; } else { st = 'Offline'; color = '#ff6482'; } }
  if (!d.enabled) { st = 'Pausado'; color = '#ffbd4a'; }
  $('alive_t').textContent = st; setState(color);
  $('psub').textContent = tab === 'painel' ? `${MODE_NAME[d.mode]} · candles de ${d.timeframe} · top ${d.top_n} moedas` : $('psub').textContent;

  let b = '';
  const bn = (k, i, t) => `<div class="banner ${k}">${ic(i)}<div>${t}</div></div>`;
  if (d.mode === 'live') b += bn('danger', 'alert', 'OPERANDO COM DINHEIRO REAL na sua conta Binance.');
  if (d.mode === 'testnet') b += bn('info', 'flask', 'Conta <b>teste</b> da Binance: ordens reais na testnet, com saldo fictício da própria Binance.');
  if (d.mode === 'dry') b += bn('info', 'cpu', '<b>Simulação:</b> preços reais do mercado, mas o capital é virtual e nenhuma ordem é enviada.');
  if (!d.auth.redis) b += bn('warn', 'alert', '<b>Banco de dados não conectado.</b> Configurações, histórico e senha não são salvos. Defina a variável DATABASE_URL (Postgres) na Vercel e faça um Redeploy.');
  if (d.wallet_error) b += bn('warn', 'alert', '<b>Não consegui ler a conta Binance:</b> ' + esc(d.wallet_error) + (/restricted|451/i.test(d.wallet_error) ? ' A Binance bloqueia algumas regiões; o servidor deve estar em <b>gru1 (São Paulo)</b>.' : ''));
  const lastErr = (d.events || []).slice().reverse().find(e => e.k === 'erro');
  if (lastErr && Date.now() - new Date(lastErr.t).getTime() < 3600e3) b += bn('warn', 'alert', '<b>Erro recente do robô:</b> ' + esc(lastErr.m) + (/restricted|451/i.test(lastErr.m) ? ' (região bloqueada pela Binance — use a região gru1)' : /-2015|invalid api/i.test(lastErr.m) ? ' (chave inválida ou sem permissão)' : ''));
  if (!d.enabled) b += bn('warn', 'pause', 'Robô <b>pausado</b>: não abre novas posições. As abertas continuam sendo monitoradas.');
  if (d.enabled && d.last_run && age > 35) b += bn('warn', 'clock', 'O robô não roda há <b>' + (age >= 120 ? Math.round(age / 60) + ' h' : age + ' min') + '</b>. Confira se o agendador (cron-job.org) está chamando a URL em Configurações → Agendador.');
  $('banners').innerHTML = b;

  drawReady(d, age);
  $('eqlabel').textContent = d.mode === 'dry' ? 'Capital virtual do robô' : 'Patrimônio do robô';
  countTo($('eq'), d.equity, money);
  const tot = d.equity - d.start_equity, tp = d.start_equity ? tot / d.start_equity * 100 : 0;
  $('eqmeta').innerHTML = `<span class="pill ${cls(tot)}">${ic('trend').replace('<svg', '<svg style="width:14px;height:14px"')}${signed(tot)} USDT</span><span class="pill ${cls(tot)}">${pct(tp)}</span><span class="mu" style="font-size:12.5px">desde ${money(d.start_equity)}</span>` + (d.wallet ? `<span class="mu" style="font-size:12.5px">· livre na Binance ${money(d.wallet.free)}</span>` : '');
  $('updated').textContent = 'Sincronizado às ' + new Date().toLocaleTimeString('pt-BR') + ago;
  $('cday').innerHTML = `<div class="eyebrow">${ic('clock')}Resultado de hoje</div><div class="stat"><div><div class="v num ${cls(d.day_pnl)}">${signed(d.day_pnl)} <span class="mu" style="font-size:13px;font-weight:600">USDT</span></div><div class="s">janela UTC · desde 00:00</div></div></div>`;
  const base = d.equity - d.day_pnl, lim = d.daily_loss_limit || 0.03, risk = d.day_pnl < 0 && base ? Math.min(100, (-d.day_pnl / (base * lim)) * 100) : 0;
  $('crisk').innerHTML = `<div class="eyebrow">${ic('shield')}Orçamento de risco do dia</div><div class="stat"><div><div class="v num">${risk.toFixed(0)}%</div><div class="s">usado do limite de ${(lim * 100).toFixed(1).replace('.', ',')}% de perda</div></div></div><div class="bar-track"><i style="width:${Math.max(2, risk)}%"></i></div>`;
  const wr = d.trades_total ? d.wins / d.trades_total * 100 : 0, ring = (p, c) => { const r = 19, ci = 2 * Math.PI * r; return `<svg viewBox="0 0 48 48" style="width:52px;height:52px;flex:none"><circle cx="24" cy="24" r="${r}" fill="none" stroke="rgba(255,255,255,.08)" stroke-width="5"/><circle cx="24" cy="24" r="${r}" fill="none" stroke="${c}" stroke-width="5" stroke-linecap="round" stroke-dasharray="${ci}" stroke-dashoffset="${ci * (1 - p / 100)}" transform="rotate(-90 24 24)"/></svg>`; };
  $('cexp').innerHTML = `<div class="eyebrow">${ic('target')}Posições abertas</div><div class="stat"><div><div class="v num">${d.open_count}<span class="mu" style="font-size:16px"> / ${d.max_open}</span></div><div class="s">em aberto: <span class="${cls(d.unrealized)}">${signed(d.unrealized)} USDT</span></div></div>${ring(d.max_open ? d.open_count / d.max_open * 100 : 0, '#8b7bff')}</div>`;
  const k = (l, v, s, extra, c) => `<div class="card stat"><div><div class="eyebrow" style="margin-bottom:6px">${l}</div><div class="v num ${c || ''}">${v}</div><div class="s">${s || '&nbsp;'}</div></div>${extra || ''}</div>`;
  $('kpis').innerHTML = k('Taxa de acerto', d.trades_total ? wr.toFixed(0) + '%' : '—', d.trades_total + ' operação(ões) · ' + d.wins + ' vencedora(s)', ring(wr, '#34e8ae')) +
    k('Fator de lucro', d.profit_factor == null ? '—' : d.profit_factor.toFixed(2).replace('.', ','), 'ganhos ÷ perdas') +
    k('Melhor / pior', d.trades_total ? signed(d.best) : '—', d.trades_total ? 'pior: ' + signed(d.worst) + ' USDT' : '&nbsp;', '', d.best > 0 ? 'up' : '') +
    k('Drawdown máximo', d.max_dd.toFixed(2).replace('.', ',') + '%', 'maior queda desde o pico', '', d.max_dd > 10 ? 'dn' : '');
  drawChart(); drawPositions(d); drawDonut(d); drawRecent(d.events || []); drawTrades(d.last_trades || []); drawWallet(d);
}

function drawReady(d, age) {
  const items = [
    ['Banco de dados conectado' + (d.auth.storage && d.auth.redis ? ' (' + d.auth.storage + ')' : ''), d.auth.redis, 'Defina DATABASE_URL (Postgres) na Vercel e faça um Redeploy.'],
    ['Senha de administrador criada', d.auth.configured, 'Crie em Configurações.'],
    ['Chaves da Binance salvas', d.mode === 'dry' ? null : d.keys[d.mode], 'Cole as chaves em Configurações → Chaves da API.'],
    ['Agendador chamando o robô', d.last_run ? age <= 35 : false, 'Cadastre a URL de Configurações → Agendador no cron-job.org (a cada 15 min).'],
    ['Robô ligado', d.enabled, 'Clique em Retomar robô em Configurações.']
  ];
  const bad = items.filter(i => i[1] === false).length;
  $('ready').innerHTML = bad ? `<div class="card" style="margin-bottom:16px"><div class="eyebrow">${ic('check')}Prontidão do sistema<span class="sp"></span><span style="text-transform:none;letter-spacing:0">${items.filter(i => i[1] === true).length}/${items.filter(i => i[1] !== null).length}</span></div><div class="chk">` +
    items.map(i => `<div><span class="ci ${i[1] === true ? 'ok' : i[1] === false ? 'no' : 'na'}">${ic(i[1] === true ? 'check' : i[1] === false ? 'x' : 'info')}</span><span>${i[0]}${i[1] === false ? `<small>${i[2]}</small>` : ''}</span></div>`).join('') + '</div></div>' : '';
}

const smooth = p => { if (p.length < 3) return p.map((q, i) => (i ? 'L' : 'M') + q[0].toFixed(1) + ' ' + q[1].toFixed(1)).join(' '); let d = 'M' + p[0][0].toFixed(1) + ' ' + p[0][1].toFixed(1);
  for (let i = 0; i < p.length - 1; i++) { const a = p[i - 1] || p[i], b = p[i], c = p[i + 1], e = p[i + 2] || c; d += ` C${(b[0] + (c[0] - a[0]) / 6).toFixed(1)} ${(b[1] + (c[1] - a[1]) / 6).toFixed(1)}, ${(c[0] - (e[0] - b[0]) / 6).toFixed(1)} ${(c[1] - (e[1] - b[1]) / 6).toFixed(1)}, ${c[0].toFixed(1)} ${c[1].toFixed(1)}`; } return d; };
function drawChart() {
  const el = $('chart'); if (!S || !S.setup_done) return;
  const all = S.equity_curve || [], now = Date.now(), win = {'1h': 3600e3, '1d': 864e5, '7d': 6048e5, all: Infinity}[range];
  let pts = all.filter(p => now - new Date(p.t).getTime() <= win); if (pts.length < 2) pts = all.slice();
  if (pts.length < 2) { el.innerHTML = `<div class="empty">${ic('activity')}O gráfico aparece depois das primeiras rodadas do robô.</div>`; return; }
  if (pts.length > 160) { const step = Math.ceil(pts.length / 160); pts = pts.filter((_, i) => i % step === 0 || i === pts.length - 1); }
  const w = el.clientWidth || 700, h = el.clientHeight || 270, L = 58, R = 12, T = 16, B = 28, ref = pts[0].v, vals = pts.map(p => p.v);
  let lo = Math.min(...vals, ref), hi = Math.max(...vals, ref); if (hi - lo < 0.01) { hi += 1; lo -= 1; } const pad = (hi - lo) * 0.14; lo -= pad; hi += pad;
  const x = i => L + (w - L - R) * i / (pts.length - 1), y = v => T + (h - T - B) * (1 - (v - lo) / (hi - lo)), up = vals[vals.length - 1] >= ref, col = up ? '#34e8ae' : '#ff6482';
  const xy = pts.map((p, i) => [x(i), y(p.v)]), line = smooth(xy), area = line + ` L${x(pts.length - 1).toFixed(1)} ${h - B} L${L} ${h - B} Z`;
  let grid = ''; for (let g = 0; g <= 3; g++) { const v = lo + (hi - lo) * g / 3, yy = y(v); grid += `<line x1="${L}" x2="${w - R}" y1="${yy}" y2="${yy}" stroke="rgba(255,255,255,.06)"/><text x="${L - 10}" y="${yy + 4}" text-anchor="end" font-size="11" fill="#677089">${money(v)}</text>`; }
  const t0 = new Date(pts[0].t), t1 = new Date(pts[pts.length - 1].t);
  el.innerHTML = `<svg viewBox="0 0 ${w} ${h}" id="csvg"><defs><linearGradient id="ag" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="${col}" stop-opacity=".32"/><stop offset="1" stop-color="${col}" stop-opacity="0"/></linearGradient><filter id="gl" x="-10%" y="-30%" width="120%" height="160%"><feGaussianBlur stdDeviation="4" result="b"/><feMerge><feMergeNode in="b"/><feMergeNode in="SourceGraphic"/></feMerge></filter></defs>${grid}
    <line x1="${L}" x2="${w - R}" y1="${y(ref)}" y2="${y(ref)}" stroke="#677089" stroke-dasharray="4 5" opacity=".7"/><path d="${area}" fill="url(#ag)"/><path d="${line}" fill="none" stroke="${col}" stroke-width="2.4" stroke-linecap="round" filter="url(#gl)"/>
    <text x="${L}" y="${h - 8}" font-size="11" fill="#677089">${ddmm(t0)} ${hhmm(t0)}</text><text x="${w - R}" y="${h - 8}" text-anchor="end" font-size="11" fill="#677089">${ddmm(t1)} ${hhmm(t1)}</text>
    <line id="xh" y1="${T}" y2="${h - B}" stroke="rgba(255,255,255,.35)" stroke-dasharray="3 4" opacity="0"/><circle id="xd" r="5.5" fill="#fff" stroke="${col}" stroke-width="3" opacity="0"/><circle cx="${xy[xy.length - 1][0]}" cy="${xy[xy.length - 1][1]}" r="4.5" fill="${col}"><animate attributeName="opacity" values="1;.3;1" dur="2s" repeatCount="indefinite"/></circle></svg><div class="tip" id="tip"></div>`;
  const svg = $('csvg'), tip = $('tip');
  svg.onpointermove = ev => { const rc = svg.getBoundingClientRect(), px = (ev.clientX - rc.left) * (w / rc.width); let i = Math.round((px - L) / (w - L - R) * (pts.length - 1)); i = Math.max(0, Math.min(pts.length - 1, i));
    const [cx, cy] = xy[i], p = pts[i], dv = p.v - ref; $('xh').setAttribute('x1', cx); $('xh').setAttribute('x2', cx); $('xh').style.opacity = 1; $('xd').setAttribute('cx', cx); $('xd').setAttribute('cy', cy); $('xd').style.opacity = 1;
    tip.innerHTML = `<span class="mu">${stamp(p.t)}</span><b class="num">${money(p.v)} USDT</b><span class="${cls(dv)}">${signed(dv)} no período</span>`; tip.style.left = Math.max(70, Math.min(rc.width - 70, cx * rc.width / w)) + 'px'; tip.style.top = (cy * rc.height / h) + 'px'; tip.style.opacity = 1; };
  svg.onpointerleave = () => { $('xh').style.opacity = 0; $('xd').style.opacity = 0; tip.style.opacity = 0; };
}

function drawPositions(d) {
  const keys = Object.keys(d.open_positions || {}); $('ptitle2').innerHTML = ic('target') + 'Posições ativas · ' + keys.length;
  if (!keys.length) { $('positions').innerHTML = `<div class="empty">${ic('candle')}Nenhuma posição aberta. O robô está monitorando o mercado.</div>`; return; }
  $('positions').innerHTML = keys.map(sym => {
    const p = d.open_positions[sym], cur = (d.prices || {})[sym], has = typeof cur === 'number', span = p.target - p.stop || 1, base = sym.split('/')[0];
    const ep = Math.max(0, Math.min(100, (p.entry - p.stop) / span * 100)), np = has ? Math.max(0, Math.min(100, (cur - p.stop) / span * 100)) : ep;
    const pnl = has ? (cur - p.entry) * p.qty : 0, pc = has ? (cur - p.entry) / p.entry * 100 : 0, moved = p.stop > (p.init_stop || p.stop) + 1e-12;
    return `<div class="prow"><div class="coin">${badge(base)}<div><b>${esc(sym)}</b><span class="num">${Number(p.qty).toLocaleString('pt-BR', {maximumFractionDigits: 6})} · entrada ${price(p.entry)}</span></div></div>
      <div><div class="meter"><i class="en" style="left:${ep}%"></i><i class="nw" style="left:${np}%"></i></div><div class="scale num"><span>Stop ${price(p.stop)}${moved ? ' ↑' : ''}${p.stop_id ? ' <span class="up">· na Binance</span>' : ''}</span><span>Alvo ${price(p.target)}</span></div></div>
      <div class="r"><div class="pnl num ${cls(pnl)}">${has ? signed(pnl) : '—'}</div><div class="mu num" style="font-size:12px">${has ? pct(pc) + ' · ' + price(cur) : ''}</div></div></div>`;
  }).join('');
}

function drawDonut(d) {
  const pos = d.open_positions || {}, segs = [], pal = ['#8b7bff', '#22d3ee', '#34e8ae', '#ffbd4a', '#ff6482', '#6aa9ff', '#e879f9', '#a3e635'];
  Object.keys(pos).forEach((s, i) => segs.push({l: s.split('/')[0], v: pos[s].qty * ((d.prices || {})[s] || pos[s].entry), c: pal[i % pal.length]}));
  const used = segs.reduce((a, b) => a + b.v, 0), cash = Math.max(0, d.equity - used); segs.push({l: 'Caixa USDT', v: cash, c: 'rgba(255,255,255,.14)'});
  const tot = segs.reduce((a, b) => a + b.v, 0) || 1, r = 52, ci = 2 * Math.PI * r; let off = 0;
  const arcs = segs.map(s => { const len = s.v / tot * ci, a = `<circle cx="70" cy="70" r="${r}" fill="none" stroke="${s.c}" stroke-width="16" stroke-dasharray="${Math.max(0, len - 2)} ${ci}" stroke-dashoffset="${-off}" transform="rotate(-90 70 70)"/>`; off += len; return a; }).join('');
  $('donut').innerHTML = `<svg viewBox="0 0 140 140"><circle cx="70" cy="70" r="${r}" fill="none" stroke="rgba(255,255,255,.05)" stroke-width="16"/>${arcs}<text x="70" y="66" text-anchor="middle" fill="#eef1f8" font-size="20" font-weight="700">${(used / tot * 100).toFixed(0)}%</text><text x="70" y="84" text-anchor="middle" fill="#677089" font-size="10" font-weight="600">INVESTIDO</text></svg>
    <div class="leg">${segs.map(s => `<div><i style="background:${s.c}"></i>${esc(s.l)}<b class="num">${(s.v / tot * 100).toFixed(1).replace('.', ',')}%</b></div>`).join('')}</div>`;
}

const EVI = {entrada: 'trend', saida: 'target', erro: 'alert', risco: 'shield', aviso: 'alert', trailing: 'activity', sistema: 'bot', scan: 'candle', info: 'info'};
const evItem = e => `<div class="tli"><span class="tdot k-${e.k}">${ic(EVI[e.k] || 'info')}</span><div class="k-${e.k === 'scan' || e.k === 'info' ? 'info' : 'x'}" style="color:${e.k === 'scan' || e.k === 'info' ? 'var(--muted)' : 'var(--text)'}">${esc(e.m)}</div><small>${stamp(e.t)}</small></div>`;
IC.bot = IC.cpu;
function drawRecent(list) { const l = list.filter(e => e.k !== 'scan' && e.k !== 'info').slice(-8).reverse(); $('recent').innerHTML = l.length ? l.map(evItem).join('') : `<div class="empty">${ic('activity')}Ainda sem atividade.</div>`; }
function drawTrades(list) {
  if (!list.length) { $('trades').innerHTML = `<div class="empty">${ic('list')}Nenhuma operação fechada ainda.</div>`; return; }
  $('trades').innerHTML = '<table class="tbl left"><thead><tr><th>Quando</th><th>Moeda</th><th>Saída</th><th>Resultado</th></tr></thead><tbody>' + list.slice().reverse().slice(0, 40).map(t => `<tr><td class="mu num">${stamp(t.time)}</td><td><b>${esc(t.sym)}</b></td><td class="${t.reason === 'ALVO' ? 'up' : t.reason === 'STOP' ? 'dn' : 'mu'}">${t.reason === 'ALVO' ? 'Alvo' : t.reason === 'STOP' ? 'Stop' : t.reason === 'SINAL' ? 'Sinal' : 'Manual'}</td><td class="num ${cls(t.pnl)}"><b>${signed(t.pnl)}</b>${t.pct != null ? ` <span class="mu">${pct(t.pct)}</span>` : ''}</td></tr>`).join('') + '</tbody></table>';
}
function drawWallet(d) {
  const el = $('wallet'); if (d.mode === 'dry' || !d.holdings || !d.holdings.length) { el.hidden = true; return; } el.hidden = false;
  const tot = d.holdings.reduce((a, b) => a + b.value, 0) || 1;
  el.innerHTML = `<div class="eyebrow">${ic('wallet')}Carteira Binance · ${d.mode === 'live' ? 'conta real' : 'conta teste'}<span class="sp"></span><span style="text-transform:none;letter-spacing:0">valor total ${money(d.account_value)} USDT</span></div>
    <div class="scroll sm"><table class="tbl left"><thead><tr><th>Ativo</th><th>Quantidade</th><th>Valor (USDT)</th><th>Participação</th></tr></thead><tbody>${d.holdings.map(h => `<tr><td><div class="coin" style="gap:10px">${badge(h.asset)}<b>${esc(h.asset)}</b></div></td><td class="num">${Number(h.amount).toLocaleString('pt-BR', {maximumFractionDigits: 6})}</td><td class="num"><b>${money(h.value)}</b></td><td style="min-width:140px"><div class="bar-track" style="margin:0"><i style="width:${(h.value / tot * 100).toFixed(1)}%;background:linear-gradient(90deg,#8b7bff,#22d3ee)"></i></div></td></tr>`).join('')}</tbody></table></div>`;
}

/* ---------- mercado ---------- */
async function loadMarket() {
  const r = await api('/api/market');
  if (!r.ok) { if (tab === 'mercado') $('market').innerHTML = `<div class="empty dn">${esc(r.data.error || 'Erro ao carregar o mercado')}</div>`; return; }
  M = r.data; drawTape(); if (tab === 'mercado') { drawHeat(); drawMarket(); }
}
function drawTape() {
  if (!M || !M.rows.length) return; const items = M.rows.slice(0, 28).map(r => `<span class="ti"><b>${esc(r.base)}</b><span class="num">${price(r.last)}</span><span class="num ${cls(r.chg || 0)}">${r.chg != null ? pct(r.chg) : ''}</span></span>`).join('');
  $('tape').hidden = false; $('tape').innerHTML = `<div class="track">${items}${items}</div>`;
}
function drawHeat() {
  const rows = M.rows.slice(0, 60); $('mmeta').textContent = M.rows.length + ' moedas · última varredura: ' + (M.scan_ts ? stamp(M.scan_ts) : 'ainda não');
  $('heat').innerHTML = rows.map((r, i) => { const c = r.chg || 0, a = Math.min(.82, .16 + Math.abs(c) / 7 * .6), bg = c >= 0 ? `rgba(52,232,174,${a})` : `rgba(255,100,130,${a})`;
    return `<div class="hmt ${i < 3 ? 'big' : ''} ${r.sg ? 'sg' : ''} ${r.open ? 'po' : ''}" style="background:${bg}" title="${esc(r.sym)} · vol ${vol(r.qv)}"><b>${esc(r.base)}</b><span class="num">${r.chg != null ? pct(c) : '--'}</span><small class="num">${price(r.last)}</small></div>`; }).join('');
}
function drawMarket() {
  if (!M) return; const q = $('mq').value.trim().toUpperCase(), only = $('onlysig').checked;
  const rows = M.rows.filter(r => (!q || r.base.includes(q)) && (!only || r.sg));
  rows.sort((a, b) => { const x = a[sortK] ?? -1e18, y = b[sortK] ?? -1e18; return (typeof x === 'string' ? x.localeCompare(y) : x - y) * sortD; });
  const th = (k, l) => `<th data-k="${k}">${l}${sortK === k ? (sortD > 0 ? ' ↑' : ' ↓') : ''}</th>`;
  $('market').innerHTML = `<table class="tbl"><thead><tr>${th('rank', '#')}${th('base', 'Moeda')}${th('last', 'Preço')}${th('chg', '24h')}${th('qv', 'Volume 24h')}${th('rsi', 'RSI')}${th('tr', 'Tendência')}${th('vr', 'Vol ×')}${th('sg', 'Sinal')}</tr></thead><tbody>` +
    rows.map(r => `<tr class="${r.open ? 'opn' : r.sg ? 'sig' : ''}"><td class="mu">${r.rank}</td><td><div class="coin" style="gap:10px">${badge(r.base)}<b>${esc(r.base)}</b>${r.open ? ' <span class="vi" style="font-size:11px">● posição</span>' : ''}</div></td><td class="num">${price(r.last)}</td><td class="num ${cls(r.chg || 0)}">${r.chg != null ? pct(r.chg) : '--'}</td><td class="num mu">${vol(r.qv)}</td><td class="num">${r.rsi ?? '—'}</td><td>${r.tr === undefined ? '<span class="mu">—</span>' : r.tr ? '<span class="up">▲ alta</span>' : '<span class="mu">lateral/baixa</span>'}</td><td class="num">${r.vr ?? '—'}</td><td>${r.sg ? '<span class="up"><b>● ENTRADA</b></span>' : '<span class="mu">—</span>'}</td></tr>`).join('') + '</tbody></table>';
  $('market').querySelectorAll('th').forEach(t => t.onclick = () => { const k = t.dataset.k; if (sortK === k) sortD = -sortD; else { sortK = k; sortD = (k === 'rank' || k === 'base') ? 1 : -1; } drawMarket(); });
}
$('mq').oninput = drawMarket; $('onlysig').onchange = drawMarket;

/* ---------- log ---------- */
const LOGF = {all: ['Tudo', () => true], trade: ['Operações', e => e.k === 'entrada' || e.k === 'saida' || e.k === 'trailing'], alert: ['Alertas', e => ['aviso', 'erro', 'risco'].includes(e.k)], sys: ['Sistema', e => e.k === 'sistema' || e.k === 'scan']};
function drawLog() {
  if (!S || !S.setup_done) return;
  $('logf').innerHTML = Object.keys(LOGF).map(k => `<button class="fchip ${logF === k ? 'on' : ''}" data-f="${k}">${LOGF[k][0]}</button>`).join('');
  $('logf').querySelectorAll('button').forEach(b => b.onclick = () => { logF = b.dataset.f; drawLog(); });
  const l = (S.events || []).filter(LOGF[logF][1]).slice().reverse();
  $('events').innerHTML = l.length ? l.map(evItem).join('') : `<div class="empty">${ic('term')}Sem registros neste filtro.</div>`;
}

/* ---------- assistente ---------- */
function stepper(n) { return `<div class="stepper">${[0, 1, 2, 3, 4].map(i => `<i class="${i <= n ? 'on' : ''}"></i>`).join('')}</div>`; }
function renderWizard() {
  const w = $('wizard'), s = W.step; let body = '', nav = '';
  const nx = (label, ok, id) => `<button class="btn primary" id="${id || 'wnext'}" ${ok ? '' : 'disabled'}>${label}${ic('arrow')}</button>`, bk = `<button class="btn" id="wback">${ic('back')}Voltar</button>`;
  if (s === 0) {
    const ok = S.auth.redis, seen = S.auth.env_seen || [];
    const help = ok ? '' : `<div class="steps" style="margin-top:14px"><b>Como resolver (uns 3 minutos) com um banco Postgres grátis:</b><br>
      1. Crie um banco em <b>neon.tech</b> (grátis, sem cartão) — ou use o Postgres do <b>Supabase</b>. Escolha a região <b>São Paulo</b> se houver.<br>
      2. Copie a <b>connection string</b>, que começa com <b>postgresql://</b>.<br>
      3. Na Vercel: <b>Settings → Environment Variables</b> → crie <b>DATABASE_URL</b> com esse valor (marque Production, Preview e Development) → <b>Save</b>.<br>
      4. Vá em <b>Deployments</b> → no deploy mais recente clique nos <b>⋯</b> → <b>Redeploy</b>. <b>É obrigatório:</b> variáveis novas só valem em deploys novos.<br>
      5. Volte aqui e clique em <b>Verificar de novo</b>.<br>As tabelas são criadas sozinhas, você não precisa rodar SQL.</div>
      <div class="banner ${seen.length ? 'warn' : 'info'}" style="margin-top:14px">${ic('info')}<div>${seen.length ? 'O servidor enxerga estas variáveis relacionadas a banco: <b>' + seen.map(esc).join(', ') + '</b>, mas nenhuma é uma URL <b>postgresql://</b> válida (ou o par REST do Upstash).' : 'O servidor <b>não recebeu nenhuma variável de banco</b>. Quase sempre falta o <b>Redeploy</b> ou a variável foi criada em outro projeto.'}</div></div>
      <div class="steps" style="margin-top:12px">Se a Vercel mostrar a variável como <b>POSTGRES_URL</b> (integração com Neon ou Supabase), também funciona: o robô reconhece os dois nomes.</div>`;
    body = `<h2>Verificação do ambiente</h2><p class="lead">Antes de tudo, preciso de um lugar para guardar suas configurações e o histórico do robô.</p><div class="chk"><div><span class="ci ${ok ? 'ok' : 'no'}">${ic(ok ? 'check' : 'x')}</span><span>Banco de dados${ok ? '<small>Conectado (' + esc(S.auth.storage || '') + ').</small>' : '<small>Não encontrado neste servidor.</small>'}</span></div><div><span class="ci ok">${ic('check')}</span><span>Servidor pronto<small>O robô precisa rodar na região gru1 (São Paulo): a Binance bloqueia IPs dos EUA.</small></span></div></div>${help}`;
    nav = `<span></span><div class="row"><button class="btn" id="wrecheck">${ic('refresh')}Verificar de novo</button>${nx('Continuar', ok)}</div>`;
  } else if (s === 1) {
    if (!S.auth.configured) body = `<h2>Crie sua senha de administrador</h2><p class="lead">Ela protege as chaves da Binance e os controles do robô. Qualquer pessoa pode <i>ver</i> o painel, mas só quem tem a senha consegue <i>alterar</i> algo.</p><div class="fg" style="grid-template-columns:1fr"><label class="f">Senha (mínimo 8 caracteres)<input class="in" id="pw1" type="password" autocomplete="new-password"></label><label class="f">Repita a senha<input class="in" id="pw2" type="password" autocomplete="new-password"></label></div>`, nav = `${bk}<button class="btn primary" id="dosetup">Criar senha${ic('arrow')}</button>`;
    else if (!isAdmin) body = `<h2>Entre como administrador</h2><p class="lead">A senha já foi criada. Digite para continuar a configuração.</p><div class="fg" style="grid-template-columns:1fr"><label class="f">Senha<input class="in" id="pw" type="password" autocomplete="current-password"></label></div>`, nav = `${bk}<button class="btn primary" id="dologin">Entrar${ic('arrow')}</button>`;
    else body = `<h2>Acesso configurado</h2><p class="lead">Você está autenticado como administrador.</p>`, nav = `${bk}${nx('Continuar', true)}`;
  } else if (s === 2) {
    const m = W.mode, mc = (k, icn, t, d) => `<div class="mode ${k === 'live' ? 'live' : ''} ${m === k ? 'on' : ''}" data-m="${k}"><div class="mi">${ic(icn)}</div><b>${t}</b><span>${d}</span></div>`;
    let extra = '';
    if (m === 'dry') extra = `<div class="fg" style="margin-top:18px;grid-template-columns:1fr"><label class="f">Capital virtual (USDT)<input class="in" id="wcash" type="number" min="10" value="${W.cash}"><span class="h">Dinheiro fictício só para a simulação. Nenhuma ordem é enviada.</span></label></div>`;
    else extra = `<div class="banner warn" style="margin:18px 0 12px">${ic('alert')}<div>Crie a chave na Binance com apenas <b>Leitura</b> e <b>Trade spot</b>. <b>Nunca ative saque.</b> ${m === 'testnet' ? 'Chaves da conta teste: <b>testnet.binance.vision</b> (login com GitHub).' : 'Chaves da conta real: Binance → Perfil → Gerenciamento de API.'}</div></div>
      <div class="fg"><label class="f">API Key<input class="in" id="wkey" type="password" autocomplete="off" placeholder="${S.keys[m] ? 'já salva — cole outra para trocar' : 'cole a API Key'}"></label><label class="f">API Secret<input class="in" id="wsec" type="password" autocomplete="off" placeholder="${S.keys[m] ? '••••••••' : 'cole o Secret'}"></label></div>
      <div class="acts"><button class="btn" id="wtest">${ic('bolt')}Salvar e testar conexão</button></div>${W.res[m] ? `<div class="result ${W.res[m].ok ? 'ok' : 'bad'}">${esc(W.res[m].t)}</div>` : ''}
      ${m === 'live' ? `<label class="f" style="margin-top:16px">Para operar com dinheiro real, digite <b style="color:var(--down)">OPERAR REAL</b><input class="in" id="wconf" value="${esc(W.confirm)}" placeholder="OPERAR REAL"></label>` : ''}`;
    body = `<h2>Qual conta o robô vai usar?</h2><p class="lead">Recomendo começar pela simulação ou pela conta teste e só migrar para a conta real depois de validar.</p><div class="modes">${mc('dry', 'cpu', 'Simulação', 'Preços reais, capital virtual. Ideal para validar a estratégia sem risco.')}${mc('testnet', 'flask', 'Conta teste', 'Ordens reais na testnet da Binance, com saldo fictício. Testa a integração completa.')}${mc('live', 'bolt', 'Conta real', 'Ordens reais com o seu dinheiro na Binance.')}</div>${extra}`;
    const ok = m === 'dry' ? W.cash >= 10 : (W.tested[m] || S.keys[m]) && (m !== 'live' || W.confirm === 'OPERAR REAL');
    nav = `${bk}${nx('Continuar', !!ok)}`;
  } else if (s === 3) {
    body = `<h2>Escolha o perfil de risco</h2><p class="lead">Você pode ajustar cada parâmetro depois, em Configurações.</p><div class="modes">${Object.keys(PRESETS).map(k => `<div class="mode ${W.preset === k ? 'on' : ''}" data-p="${k}"><div class="mi">${ic(k === 'conservador' ? 'shield' : k === 'equilibrado' ? 'target' : 'flame')}</div><b>${k[0].toUpperCase() + k.slice(1)}</b><span>${PDESC[k]}</span></div>`).join('')}</div>`;
    nav = `${bk}${nx('Continuar', true)}`;
  } else {
    body = `<h2>Ative o agendador e ligue o robô</h2><p class="lead">A Vercel não mantém programas rodando sozinhos, então um agendador gratuito precisa chamar a URL abaixo a cada 15 minutos.</p>
      <div class="url">${esc(W.cron || 'carregando...')}</div><div class="acts"><button class="btn" id="wcopy">${ic('copy')}Copiar URL</button></div>
      <div class="steps" style="margin-top:14px">1. Crie uma conta grátis em <b>cron-job.org</b><br>2. <b>Create cronjob</b> → cole a URL acima<br>3. Agende <b>a cada 15 minutos</b> (ou 1 minuto, para stops mais precisos) e salve<br>Se preferir, pule agora: o botão <b>Rodar agora</b> executa uma rodada manual.</div>
      <div class="banner info" style="margin-top:16px">${ic('info')}<div>Resumo: <b>${MODE_NAME[W.mode]}</b> · perfil <b>${W.preset}</b>${W.mode === 'dry' ? ' · capital virtual ' + money(W.cash) + ' USDT' : ''}</div></div>`;
    nav = `${bk}<button class="btn primary" id="wfinish">${ic('bolt')}Concluir e ligar o robô</button>`;
  }
  w.innerHTML = `<div class="wbox"><div class="wh"><svg><use href="#bot"/></svg><div><h1>Vamos configurar seu robô</h1><p>Etapa ${s + 1} de 5</p></div></div>${stepper(s)}<div class="card glow">${body}<div class="wnav">${nav}</div></div></div>`;
  bindWizard();
}
function bindWizard() {
  const w = $('wizard'), q = id => w.querySelector('#' + id);
  if (q('wback')) q('wback').onclick = () => { W.step = Math.max(0, W.step - 1); renderWizard(); };
  if (q('wnext')) q('wnext').onclick = async () => { if (W.step === 3 || W.step === 2) { /* segue */ } W.step++; if (W.step === 4) await loadWizardCron(); renderWizard(); };
  if (q('wrecheck')) q('wrecheck').onclick = async () => { await loadStatus(); renderWizard(); };
  if (q('dosetup')) q('dosetup').onclick = async () => { const a = q('pw1').value, b = q('pw2').value; if (a.length < 8) return toast('A senha precisa ter pelo menos 8 caracteres', true); if (a !== b) return toast('As senhas não conferem', true);
    const r = await api('/api/auth/setup', {password: a}); if (!r.ok) return toast(r.data.error || 'Erro', true); adminPw = a; try { localStorage.setItem('bot_admin', a); } catch (e) {} isAdmin = true; await loadStatus(); W.step = 2; renderWizard(); };
  if (q('dologin')) { const go = async () => { adminPw = q('pw').value; const r = await api('/api/auth/check'); if (!r.ok) { adminPw = ''; return toast(r.data.error || 'Senha incorreta', true); } try { localStorage.setItem('bot_admin', adminPw); } catch (e) {} isAdmin = true; W.step = 2; renderWizard(); }; q('dologin').onclick = go; q('pw').addEventListener('keydown', e => { if (e.key === 'Enter') go(); }); }
  w.querySelectorAll('[data-m]').forEach(el => el.onclick = () => { W.mode = el.dataset.m; renderWizard(); });
  w.querySelectorAll('[data-p]').forEach(el => el.onclick = () => { W.preset = el.dataset.p; renderWizard(); });
  if (q('wcash')) q('wcash').oninput = e => { W.cash = parseFloat(e.target.value) || 0; const b = q('wnext'); if (b) b.disabled = W.cash < 10; };
  if (q('wconf')) q('wconf').oninput = e => { W.confirm = e.target.value.trim(); const b = q('wnext'); if (b) b.disabled = !((W.tested.live || S.keys.live) && W.confirm === 'OPERAR REAL'); };
  if (q('wtest')) q('wtest').onclick = async () => { const env = W.mode, k = q('wkey').value.trim(), s = q('wsec').value.trim();
    if (k || s) { if (!(k && s)) return toast('Preencha a Key e o Secret', true); const sv = await api('/api/config', {keys: {[env]: {key: k, secret: s}}}); if (!sv.ok) return toast(sv.data.error || 'Erro ao salvar', true); S.keys[env] = true; }
    if (!S.keys[env]) return toast('Cole a API Key e o Secret primeiro', true);
    q('wtest').disabled = true; const r = await api('/api/test-connection', {env}); const d = r.data;
    if (!r.ok) W.res[env] = {ok: false, t: d.error || 'Falha na conexão'};
    else { let t = `✔ Conectado · saldo ${d.quote}: ${money(d.free)} livre / ${money(d.total)} total`; let ok = true; if (d.permissions) { t += `\nPermissões: leitura ${d.permissions.leitura ? 'sim' : 'não'} · trade ${d.permissions.trade_spot ? 'sim' : 'não'} · saque ${d.permissions.saque ? 'SIM ⚠' : 'não'}`; if (d.permissions.saque) { ok = false; t += '\n⚠ Esta chave PERMITE SAQUE. Crie outra sem essa permissão.'; } } W.res[env] = {ok, t}; W.tested[env] = ok; }
    renderWizard(); };
  if (q('wcopy')) q('wcopy').onclick = () => { try { navigator.clipboard.writeText(W.cron); toast('URL copiada'); } catch (e) { toast('Copie manualmente', true); } };
  if (q('wfinish')) q('wfinish').onclick = finishWizard;
}
async function loadWizardCron() { const r = await api('/api/config'); if (r.ok) { CFG = r.data.config; W.cron = location.origin + '/api/cron?token=' + CFG.cron_token; } }
async function finishWizard() {
  const b = $('wfinish'); b.disabled = true; const body = Object.assign({}, PRESETS[W.preset], {mode: W.mode, setup_done: true, enabled: true});
  if (W.mode === 'dry') body.start_cash = W.cash; if (W.mode === 'live') body.live_confirm = W.confirm;
  const r = await api('/api/config', body); if (!r.ok) { b.disabled = false; return toast(r.data.error || 'Erro ao concluir', true); }
  CFG = r.data.config; toast('Robô ligado! Executando a primeira rodada...'); W.open = false; booted = false; await api('/api/cron'); await loadStatus(); setTab('painel');
}


/* ---------- construtor de regras ---------- */
let RB = null, IND_SPEC = [];
const clone = o => JSON.parse(JSON.stringify(o));
const OPS_LBL = {'>': 'maior que', '<': 'menor que', '>=': 'maior ou igual a', '<=': 'menor ou igual a', cross_up: 'cruza para cima de', cross_down: 'cruza para baixo de'};
const indDef = id => IND_SPEC.find(i => i.id === id);
const mkInd = (id, p) => { const d = indDef(id), base = {}; (d ? d.params : []).forEach(x => base[x.k] = x.default); return {ind: id, p: Object.assign(base, p || {})}; };
const normOp = o => (o && 'num' in o) ? {num: Number(o.num) || 0} : (o && indDef(o.ind) ? mkInd(o.ind, o.p) : mkInd('close'));
function normRB(s) { s = clone(s || {type: 'builtin'}); ['entry', 'exit'].forEach(g => { s[g] = s[g] || {}; s[g].logic = s[g].logic || (g === 'entry' ? 'all' : 'any'); s[g].rules = (s[g].rules || []).map(r => ({a: normOp(r.a), op: r.op, b: normOp(r.b)})); }); s.type = s.type === 'custom' ? 'custom' : 'builtin'; return s; }
const I = (id, p) => ({ind: id, p: p || {}}), V = n => ({num: n}), RR = (a, op, b) => ({a, op, b});
const TEMPLATES = [
  {n: 'Cruzamento de médias', d: 'Compra quando a EMA 9 cruza acima da EMA 21 e sai quando cruza abaixo.', s: {type: 'custom', entry: {logic: 'all', rules: [RR(I('ema', {n: 9}), 'cross_up', I('ema', {n: 21}))]}, exit: {logic: 'any', rules: [RR(I('ema', {n: 9}), 'cross_down', I('ema', {n: 21}))]}}},
  {n: 'RSI sobrevendido na tendência', d: 'Preço acima da EMA 200 e RSI abaixo de 30. Sai com RSI acima de 60.', s: {type: 'custom', entry: {logic: 'all', rules: [RR(I('close'), '>', I('ema', {n: 200})), RR(I('rsi', {n: 14}), '<', V(30))]}, exit: {logic: 'any', rules: [RR(I('rsi', {n: 14}), '>', V(60))]}}},
  {n: 'Rompimento de máxima', d: 'Fecha acima da máxima de 20 velas com volume 1,5× a média. Sai abaixo da mínima de 10 velas.', s: {type: 'custom', entry: {logic: 'all', rules: [RR(I('close'), '>', I('highest', {n: 20})), RR(I('volume_ratio', {n: 20}), '>', V(1.5))]}, exit: {logic: 'any', rules: [RR(I('close'), '<', I('lowest', {n: 10}))]}}},
  {n: 'Reversão nas Bandas de Bollinger', d: 'Fecha abaixo da banda inferior com RSI baixo. Sai ao voltar à média de 20.', s: {type: 'custom', entry: {logic: 'all', rules: [RR(I('close'), '<', I('bb_lower', {n: 20, k: 2})), RR(I('rsi', {n: 14}), '<', V(35))]}, exit: {logic: 'any', rules: [RR(I('close'), '>', I('sma', {n: 20}))]}}},
  {n: 'MACD virando para cima', d: 'Histograma do MACD cruza acima de zero com preço acima da EMA 50.', s: {type: 'custom', entry: {logic: 'all', rules: [RR(I('macd_hist'), 'cross_up', V(0)), RR(I('close'), '>', I('ema', {n: 50}))]}, exit: {logic: 'any', rules: [RR(I('macd_hist'), 'cross_down', V(0))]}}}
];
function operandHtml(g, i, side, o) {
  const key = `${g}:${i}:${side}`, isNum = 'num' in o;
  const opts = IND_SPEC.map(d => `<option value="${d.id}" ${o.ind === d.id ? 'selected' : ''}>${esc(d.label)}</option>`).join('') + `<option value="__num" ${isNum ? 'selected' : ''}>Número fixo</option>`;
  const extra = isNum ? `<input class="in" type="number" step="any" data-rbn="${key}" value="${o.num}">`
    : `<div class="pp">${indDef(o.ind).params.map(p => `<label>${p.k === 'n' ? 'períodos' : p.k === 'k' ? 'desvios' : p.k}<input class="in" type="number" step="${Number.isInteger(p.default) ? 1 : 'any'}" min="${p.min}" max="${p.max}" data-rbp="${key}:${p.k}" value="${o.p[p.k]}"></label>`).join('')}</div>`;
  return `<div class="opd"><select class="in" data-rbo="${key}">${opts}</select>${extra}</div>`;
}
function ruleHtml(g, i, r) {
  return `<div class="rule">${operandHtml(g, i, 'a', r.a)}<select class="in" data-rbop="${g}:${i}">${Object.keys(OPS_LBL).map(k => `<option value="${k}" ${r.op === k ? 'selected' : ''}>${OPS_LBL[k]}</option>`).join('')}</select>${operandHtml(g, i, 'b', r.b)}<button class="btn sm danger" data-rbdel="${g}:${i}" title="Remover regra" style="padding:8px">${ic('x')}</button></div>`;
}
function groupHtml(g, title, desc) {
  const grp = RB[g];
  return `<div style="margin-bottom:22px"><div class="eyebrow" style="margin-bottom:4px">${title}</div><div class="mu" style="font-size:12.5px;margin-bottom:12px">${desc}</div>
    <div class="lg"><span class="mu" style="font-size:12.5px">Disparar quando</span><select class="in" style="width:auto" data-rblogic="${g}"><option value="all" ${grp.logic === 'all' ? 'selected' : ''}>TODAS as regras forem verdadeiras (E)</option><option value="any" ${grp.logic === 'any' ? 'selected' : ''}>QUALQUER regra for verdadeira (OU)</option></select></div>
    ${grp.rules.length ? grp.rules.map((r, i) => (i ? `<div class="conn">${grp.logic === 'all' ? 'E' : 'OU'}</div>` : '') + ruleHtml(g, i, r)).join('') : `<div class="empty" style="padding:14px">${g === 'entry' ? 'Adicione pelo menos 1 regra de entrada.' : 'Sem regras de saída: a posição só fecha por stop, alvo ou stop móvel.'}</div>`}
    <div style="margin-top:10px"><button class="btn sm" data-rbadd="${g}">${ic('plus')}Adicionar regra</button></div></div>`;
}
function rbInner() {
  const custom = RB.type === 'custom';
  return `<div class="modes" style="margin-bottom:18px"><div class="mode ${!custom ? 'on' : ''}" data-rbtype="builtin"><div class="mi">${ic('target')}</div><b>Estratégia padrão</b><span>Pullback em tendência de alta, com os parâmetros da seção acima.</span></div>
    <div class="mode ${custom ? 'on' : ''}" data-rbtype="custom"><div class="mi">${ic('flask')}</div><b>Estratégia personalizada</b><span>Suas regras de entrada e saída. Stop, alvo e risco continuam valendo.</span></div></div>
    ${custom ? `<div class="eyebrow" style="margin-bottom:8px">Modelos prontos</div><div class="tmpls">${TEMPLATES.map((t, i) => `<button class="tmpl" data-tmpl="${i}"><b>${esc(t.n)}</b><span>${esc(t.d)}</span></button>`).join('')}</div>
    ${groupHtml('entry', 'Regras de ENTRADA', 'O robô compra quando estas condições se verificam no fechamento da vela.')}${groupHtml('exit', 'Regras de SAÍDA (opcional)', 'Fecha a posição quando estas condições se verificam, além do stop e do alvo.')}` : ''}
    <div class="card" style="background:rgba(0,0,0,.2);margin-top:6px"><div class="eyebrow" style="margin-bottom:8px">${ic('activity')}Backtest · teste em dados históricos reais</div>
    <div class="steps" style="margin-bottom:12px">Roda a estratégia acima (mesmo sem salvar) nas últimas ~1000 velas das maiores moedas, com os parâmetros de risco do formulário.</div>
    <div class="row"><label class="f" style="flex-direction:row;align-items:center;gap:10px">Moedas<select class="in" id="btn_n" style="width:auto"><option>5</option><option selected>8</option><option>12</option><option>15</option></select></label><button class="btn primary" id="btrun">${ic('play')}Rodar backtest</button></div><div id="btres"></div></div>`;
}
function rbSection() {
  if (!RB) return '';
  return `<div class="card" style="margin-bottom:16px"><div class="sec"><div class="si">${ic('flask')}</div><div><h3>Construtor de regras</h3><p>Crie sua própria estratégia combinando indicadores, sem escrever código.</p></div></div><div id="rb">${rbInner()}</div></div>`;
}
const refreshRB = () => { const el = $('rb'); if (el) el.innerHTML = rbInner(); };
$('cfg').addEventListener('click', e => {
  const t = e.target.closest('[data-rbtype],[data-rbadd],[data-rbdel],[data-tmpl],#btrun'); if (!t || !RB) return;
  if (t.dataset.rbtype) { RB.type = t.dataset.rbtype; refreshRB(); }
  else if (t.dataset.rbadd) { RB[t.dataset.rbadd].rules.push({a: mkInd('rsi'), op: '<', b: {num: 30}}); refreshRB(); }
  else if (t.dataset.rbdel) { const [g, i] = t.dataset.rbdel.split(':'); RB[g].rules.splice(+i, 1); refreshRB(); }
  else if (t.dataset.tmpl !== undefined) { RB = normRB(TEMPLATES[+t.dataset.tmpl].s); refreshRB(); toast('Modelo aplicado. Rode o backtest e depois salve.'); }
  else if (t.id === 'btrun') runBacktest();
});
$('cfg').addEventListener('change', e => {
  const t = e.target; if (!RB) return;
  if (t.dataset.rblogic) { RB[t.dataset.rblogic].logic = t.value; refreshRB(); }
  else if (t.dataset.rbop) { const [g, i] = t.dataset.rbop.split(':'); RB[g].rules[+i].op = t.value; }
  else if (t.dataset.rbo) { const [g, i, s] = t.dataset.rbo.split(':'); RB[g].rules[+i][s] = t.value === '__num' ? {num: 0} : mkInd(t.value); refreshRB(); }
});
$('cfg').addEventListener('input', e => {
  const t = e.target; if (!RB) return; const v = parseFloat(t.value); if (isNaN(v)) return;
  if (t.dataset.rbn) { const [g, i, s] = t.dataset.rbn.split(':'); RB[g].rules[+i][s].num = v; }
  else if (t.dataset.rbp) { const [g, i, s, k] = t.dataset.rbp.split(':'); RB[g].rules[+i][s].p[k] = v; }
});
async function runBacktest() {
  const box = $('btres'), btn = $('btrun'); btn.disabled = true; box.innerHTML = '<div class="empty">Buscando candles e simulando... pode levar até 1 minuto.</div>';
  const r = await api('/api/backtest', {strategy: RB, symbols: parseInt($('btn_n').value), params: collect()}); btn.disabled = false;
  if (!r.ok) { box.innerHTML = `<div class="result bad">${esc(r.data.error || 'Falha no backtest')}</div>`; return; }
  box.innerHTML = renderBT(r.data);
}
function renderBT(d) {
  const m = d.metrics, k = (l, v, s, c) => `<div class="card"><div class="eyebrow" style="margin-bottom:4px">${l}</div><div class="v num ${c || ''}">${v}</div><div class="mu" style="font-size:12px">${s || '&nbsp;'}</div></div>`;
  const days = d.from && d.to ? Math.max(1, Math.round((new Date(d.to) - new Date(d.from)) / 864e5)) : 0;
  let chart = '';
  if (d.equity.length > 1) { const w = 640, h = 150, vals = d.equity.map(p => p.v), lo = Math.min(...vals, 100), hi = Math.max(...vals, 100), pad = (hi - lo || 1) * .12, x = i => 8 + (w - 16) * i / (d.equity.length - 1), y = v => 10 + (h - 20) * (1 - (v - (lo - pad)) / ((hi + pad) - (lo - pad)));
    const col = vals[vals.length - 1] >= 100 ? '#34e8ae' : '#ff6482', line = smooth(vals.map((v, i) => [x(i), y(v)]));
    chart = `<svg viewBox="0 0 ${w} ${h}" style="width:100%;height:auto;margin:6px 0"><line x1="8" x2="${w - 8}" y1="${y(100)}" y2="${y(100)}" stroke="#677089" stroke-dasharray="4 5"/><path d="${line} L${x(vals.length - 1)} ${h - 10} L8 ${h - 10} Z" fill="${col}" opacity=".12"/><path d="${line}" fill="none" stroke="${col}" stroke-width="2.2"/></svg>`; }
  if (!m.trades) return `<div class="banner warn" style="margin-top:14px">${ic('alert')}<div>Nenhuma operação nesse período com estas regras. Afrouxe as condições, troque o timeframe ou aumente o número de moedas.</div></div>`;
  return `<div class="bt">${k('Retorno da estratégia', (m.total_return >= 0 ? '+' : '') + m.total_return.toFixed(2).replace('.', ',') + '%', 'capital inicial = 100', cls(m.total_return))}${k('Só comprar e segurar', (m.buy_hold >= 0 ? '+' : '') + m.buy_hold.toFixed(2).replace('.', ',') + '%', 'média das moedas', cls(m.buy_hold))}${k('Operações', m.trades, 'duração média ' + m.avg_hold + ' velas')}${k('Taxa de acerto', m.win_rate.toFixed(0) + '%', 'saídas: ' + Object.keys(m.exits).map(x => x + ' ' + m.exits[x]).join(' · '))}${k('Fator de lucro', m.profit_factor == null ? '—' : m.profit_factor.toFixed(2).replace('.', ','), 'ganhos ÷ perdas')}${k('Drawdown máximo', m.max_dd.toFixed(2).replace('.', ',') + '%', 'maior queda', m.max_dd > 10 ? 'dn' : '')}${k('Média por operação', (m.avg_trade >= 0 ? '+' : '') + m.avg_trade.toFixed(2).replace('.', ',') + '%', 'melhor ' + pct(m.best) + ' · pior ' + pct(m.worst))}</div>
    ${chart}<div class="scroll sm" style="margin-top:8px"><table class="tbl left"><thead><tr><th>Moeda</th><th>Operações</th><th>Acertos</th><th>Retorno somado</th></tr></thead><tbody>${d.per_symbol.map(s => `<tr><td><b>${esc(s.sym)}</b></td><td class="num">${s.trades}</td><td class="num">${s.wins}</td><td class="num ${cls(s.ret)}"><b>${pct(s.ret)}</b></td></tr>`).join('')}</tbody></table></div>
    <div class="steps" style="margin-top:12px"><b>Como ler:</b> janela de ${d.symbols} moedas em candles de ${d.timeframe}, cerca de ${days} dia(s) de histórico (${d.candles} velas). Entra na abertura da vela seguinte ao sinal; stop e alvo por ATR; taxas incluídas. Cada moeda é simulada isoladamente e os resultados são combinados no tempo, sem o limite de posições simultâneas nem slippage. <b>Resultado passado não garante resultado futuro</b>, e períodos curtos enganam: use timeframes maiores (1h, 4h) para janelas mais longas.</div>`;
}

/* ---------- configurações ---------- */
async function loadConfigTab() {
  if (!S) return; if (isAdmin) { const r = await api('/api/config'); if (r.ok) { CFG = r.data.config; selMode = CFG.mode; IND_SPEC = r.data.indicators || IND_SPEC; if (!RB) RB = normRB(CFG.strategy); } else if (r.status === 401) { isAdmin = false; applyAdminUI(); } }
  renderConfig();
}
function authBox(title, lead, body) { return `<div class="card glow" style="max-width:460px;margin:6vh auto 0"><div class="sec"><div class="si">${ic('lock')}</div><div><h3>${title}</h3><p>${lead}</p></div></div>${body}</div>`; }
function renderConfig() {
  const el = $('cfg'); $('savebar').hidden = !(tab === 'config' && isAdmin && CFG);
  if (!isAdmin || !CFG) { el.innerHTML = authBox('Acesso do administrador', 'Digite a senha para alterar o robô.', `<div class="fg" style="grid-template-columns:1fr"><input class="in" id="pw" type="password" placeholder="Senha de administrador" autocomplete="current-password"></div><div class="acts"><button class="btn primary" id="dologin">Entrar${ic('arrow')}</button></div>`);
    const go = async () => { adminPw = $('pw').value; const r = await api('/api/auth/check'); if (!r.ok) { adminPw = ''; return toast(r.data.error || 'Senha incorreta', true); } try { localStorage.setItem('bot_admin', adminPw); } catch (e) {} isAdmin = true; applyAdminUI(); await loadConfigTab(); };
    $('dologin').onclick = go; $('pw').addEventListener('keydown', e => { if (e.key === 'Enter') go(); }); return; }
  const num = (k, l, h, st) => `<label class="f">${l}<input class="in" data-k="${k}" data-t="num" type="number" step="${st || 'any'}" value="${CFG[k]}"><span class="h">${h || ''}</span></label>`;
  const chk = (k, t, h) => `<label class="sw"><input type="checkbox" data-k="${k}" ${CFG[k] ? 'checked' : ''}><div><b>${t}</b><span>${h}</span></div></label>`;
  const sec = (i, t, d, inner) => `<div class="card" style="margin-bottom:16px"><div class="sec"><div class="si">${ic(i)}</div><div><h3>${t}</h3><p>${d}</p></div></div>${inner}</div>`;
  const keyBox = (env, t, hint) => `<div class="card" style="background:rgba(0,0,0,.18)"><div class="eyebrow" style="margin-bottom:6px">${t}</div><div class="steps" style="margin-bottom:12px">${hint}</div><div class="fg" style="grid-template-columns:1fr"><label class="f">API Key<input class="in" type="password" data-key="${env}.key" autocomplete="off" placeholder="${CFG.keys[env].set ? CFG.keys[env].hint + ' (salva)' : 'cole a API Key'}"></label><label class="f">API Secret<input class="in" type="password" data-key="${env}.secret" autocomplete="off" placeholder="${CFG.keys[env].set ? '•••••••• (salvo)' : 'cole o Secret'}"></label></div><div class="acts"><button class="btn" data-test="${env}">${ic('bolt')}Testar conexão</button>${CFG.keys[env].set ? `<button class="btn danger" data-clear="${env}">Apagar chaves</button>` : ''}</div><div class="result" id="res-${env}" hidden></div></div>`;
  const mc = (k, i, t, d) => `<div class="mode ${k === 'live' ? 'live' : ''}" data-m="${k}"><div class="mi">${ic(i)}</div><b>${t}</b><span>${d}</span></div>`, url = location.origin + '/api/cron?token=' + CFG.cron_token, tfs = ['1m', '3m', '5m', '15m', '30m', '1h', '2h', '4h'];
  el.innerHTML =
    sec('bolt', 'Conta e modo de operação', 'Cada modo tem histórico e capital próprios. Para trocar, feche as posições abertas.', `<div class="modes">${mc('dry', 'cpu', 'Simulação', 'Preços reais, capital virtual. Nenhuma ordem enviada.')}${mc('testnet', 'flask', 'Conta teste', 'Ordens reais na testnet da Binance (saldo fictício).')}${mc('live', 'bolt', 'Conta real', 'Ordens reais com seu dinheiro. Exige confirmação.')}</div>`) +
    sec('key', 'Chaves da API Binance', 'Guardadas no seu banco de dados. Nunca são exibidas de volta.', `<div class="banner warn" style="margin-bottom:14px">${ic('alert')}<div>Ative só <b>Leitura</b> e <b>Trade spot</b>. <b>Nunca ative saque.</b> A Vercel não tem IP fixo, então a restrição por IP da Binance não é possível — a chave sem saque é a sua proteção.</div></div><div class="fg" style="grid-template-columns:repeat(auto-fit,minmax(300px,1fr))">${keyBox('testnet', 'Conta teste', 'Crie em <b>testnet.binance.vision</b> (login com GitHub) → Generate HMAC-SHA-256 Key.')}${keyBox('live', 'Conta real', 'Binance → Perfil → Gerenciamento de API → criar chave HMAC (leitura + trade spot).')}</div>`) +
    sec('candle', 'Estratégia', 'Pullback em tendência de alta: entra quando o RSI volta a subir dentro de uma tendência, com volume.', `<div class="row" style="margin-bottom:16px"><span class="mu" style="font-size:12.5px">Perfis rápidos:</span>${Object.keys(PRESETS).map(k => `<button class="btn sm" data-preset="${k}">${k[0].toUpperCase() + k.slice(1)}</button>`).join('')}</div><div class="fg">
      <label class="f">Timeframe<select class="in" data-k="timeframe">${tfs.map(t => `<option ${CFG.timeframe === t ? 'selected' : ''}>${t}</option>`).join('')}</select><span class="h">candle analisado</span></label>
      ${num('top_n', 'Moedas analisadas', 'top por volume (5 a 100)', 1)}${num('ema_fast', 'EMA rápida', 'ex: 20', 1)}${num('ema_slow', 'EMA lenta', 'ex: 50', 1)}${num('ema_trend', 'EMA de tendência', 'ex: 200', 1)}${num('rsi_period', 'RSI período', 'ex: 14', 1)}${num('rsi_entry', 'RSI de entrada', 'cruza para cima deste nível')}${num('vol_ratio', 'Volume mínimo ×', 'vs. média de 20 candles')}${num('atr_period', 'ATR período', 'ex: 14', 1)}
      <label class="f">Lista negra<input class="in" data-k="blacklist" value="${esc((CFG.blacklist || []).join(', '))}" placeholder="ex: DOGE, SHIB"><span class="h">moedas que o robô nunca opera</span></label><label class="f">Lista branca<input class="in" data-k="whitelist" value="${esc((CFG.whitelist || []).join(', '))}" placeholder="vazio = todas do top"><span class="h">se preenchida, só opera estas</span></label></div>`) +
    rbSection() +
    sec('shield', 'Gestão de risco', 'Defina quanto o robô pode arriscar.', `<div class="fg">${num('risk_per_trade', 'Risco por operação (%)', 'do capital')}${num('max_position_pct', 'Posição máxima (%)', 'do capital por moeda')}${num('max_open', 'Posições simultâneas', '1 a 20', 1)}${num('daily_loss_limit', 'Perda diária máxima (%)', 'pausa novas entradas')}${num('atr_stop', 'Stop (× ATR)', 'distância do stop')}${num('atr_target', 'Alvo (× ATR)', 'distância do alvo')}${num('trail_atr', 'Stop móvel (× ATR)', 'distância do trailing')}${num('start_cash', 'Capital virtual (simulação)', 'vale ao zerar o histórico')}${num('fee', 'Taxa por ordem (%)', 'estimativa')}${num('slippage', 'Slippage (%)', 'só simulação')}</div><div class="fg" style="margin-top:16px">${chk('trailing', 'Stop móvel (trailing)', 'sobe o stop quando o lucro passa de 1R')}${chk('stop_on_exchange', 'Stop real na Binance', 'conta teste/real: ordem de stop protege entre as rodadas')}</div>`) +
    sec('cpu', 'Controle do robô', 'Ações imediatas.', `<div class="acts" style="margin-top:0">${S.enabled ? `<button class="btn" data-ctl="pause">${ic('pause')}Pausar novas entradas</button>` : `<button class="btn good" data-ctl="resume">${ic('play')}Retomar robô</button>`}<button class="btn danger" data-ctl="close_all" data-confirm="Fechar TODAS as posições abertas (${MODE_NAME[CFG.mode]}) a mercado agora?">Fechar todas as posições</button><button class="btn danger" data-ctl="reset" data-confirm="Zerar histórico, curva e capital do modo ${MODE_NAME[CFG.mode]}? (não afeta a Binance)">Zerar histórico do modo</button></div>`) +
    sec('server', 'Agendador (rodar sozinho 24/7)', 'A Vercel precisa que algo chame o robô de tempos em tempos.', `<div class="steps" style="margin-bottom:12px">Cadastre esta URL no <b>cron-job.org</b> (grátis) a cada <b>15 minutos</b> — ou 1 minuto para stops mais precisos. Não precisa de cabeçalho.</div><div class="url">${esc(url)}</div><div class="acts"><button class="btn" id="copyurl">${ic('copy')}Copiar URL</button><button class="btn danger" data-ctl="new_token" data-confirm="Gerar novo token? A URL antiga deixa de funcionar.">Gerar novo token</button></div>`) +
    sec('lock', 'Segurança', 'Senha de administrador.', `<div class="row"><input class="in" id="newpw" type="password" placeholder="Nova senha" style="max-width:320px" autocomplete="new-password"><button class="btn" id="chpw">Trocar senha</button><button class="btn danger" id="logout">Sair do modo administrador</button></div>`);
  el.querySelectorAll('.mode[data-m]').forEach(m => m.onclick = () => { selMode = m.dataset.m; markModes(); }); markModes();
  el.querySelectorAll('[data-preset]').forEach(b => b.onclick = () => applyPreset(b.dataset.preset)); el.querySelectorAll('[data-test]').forEach(b => b.onclick = () => testConn(b.dataset.test));
  el.querySelectorAll('[data-clear]').forEach(b => b.onclick = () => clearKeys(b.dataset.clear)); el.querySelectorAll('[data-ctl]').forEach(b => b.onclick = () => ctl(b.dataset.ctl, b.dataset.confirm));
  $('copyurl').onclick = () => { try { navigator.clipboard.writeText(url); toast('URL copiada'); } catch (e) { toast('Copie manualmente', true); } };
  $('chpw').onclick = async () => { const p = $('newpw').value, r = await api('/api/control', {action: 'change_password', password: p}); if (r.ok) { adminPw = p; try { localStorage.setItem('bot_admin', p); } catch (e) {} toast('Senha alterada'); $('newpw').value = ''; } else toast(r.data.error || 'Erro', true); };
  $('logout').onclick = () => { adminPw = ''; isAdmin = false; CFG = null; RB = null; try { localStorage.removeItem('bot_admin'); } catch (e) {} applyAdminUI(); renderConfig(); };
}
function markModes() { document.querySelectorAll('#cfg .mode[data-m]').forEach(m => m.classList.toggle('on', m.dataset.m === selMode)); }
function applyPreset(n) { const p = PRESETS[n]; Object.keys(p).forEach(k => { const e = document.querySelector(`[data-k="${k}"]`); if (!e) return; if (e.type === 'checkbox') e.checked = p[k]; else e.value = p[k]; }); toast('Perfil ' + n + ' aplicado. Clique em Salvar.'); }
function collect() {
  const out = {}; document.querySelectorAll('#cfg [data-k]').forEach(e => { const k = e.dataset.k; out[k] = e.type === 'checkbox' ? e.checked : e.dataset.t === 'num' ? parseFloat(e.value) : e.value; });
  const keys = {}; document.querySelectorAll('#cfg [data-key]').forEach(e => { const v = e.value.trim(); if (!v) return; const [env, f] = e.dataset.key.split('.'); (keys[env] = keys[env] || {})[f] = v; }); if (Object.keys(keys).length) out.keys = keys; return out;
}
async function saveCfg() {
  const body = collect(); body.strategy = RB;
  if (selMode !== CFG.mode) { if (selMode === 'live') { const t = prompt('ATENÇÃO: você vai operar com DINHEIRO REAL.\n\nPara confirmar, digite exatamente: OPERAR REAL'); if (t !== 'OPERAR REAL') return toast('Troca para conta real cancelada', true); body.live_confirm = t; } body.mode = selMode; }
  const r = await api('/api/config', body);
  if (r.ok) { CFG = r.data.config; selMode = CFG.mode; RB = normRB(CFG.strategy); toast('Configurações salvas'); await loadStatus(); renderConfig(); } else toast(r.data.error || 'Erro ao salvar', true);
}
async function testConn(env) {
  const keys = collect().keys; if (keys && keys[env]) { const s = await api('/api/config', {keys: {[env]: keys[env]}}); if (!s.ok) return toast(s.data.error || 'Erro ao salvar', true); CFG = s.data.config; }
  const box = $('res-' + env); box.hidden = false; box.className = 'result'; box.textContent = 'Testando conexão...';
  const r = await api('/api/test-connection', {env}); if (!r.ok) { box.className = 'result bad'; box.textContent = r.data.error || 'Falha'; return; }
  const d = r.data; let t = `✔ Conectado\nSaldo ${d.quote}: livre ${money(d.free)} · total ${money(d.total)}`; if (d.assets && d.assets.length) t += '\nAtivos: ' + d.assets.map(a => a[0] + ' ' + a[1]).join(' · '); box.className = 'result ok';
  if (d.permissions) { t += `\nPermissões: leitura ${d.permissions.leitura ? 'sim' : 'não'} · trade spot ${d.permissions.trade_spot ? 'sim' : 'não'} · saque ${d.permissions.saque ? 'SIM ⚠' : 'não'}`; if (d.permissions.saque) { t += '\n⚠ Esta chave PERMITE SAQUE. Crie outra sem essa permissão antes de usar.'; box.className = 'result bad'; } }
  box.textContent = t; const sv = await api('/api/config'); if (sv.ok) CFG = sv.data.config;
}
async function clearKeys(env) { if (!confirm('Apagar as chaves deste ambiente?')) return; const r = await api('/api/config', {keys: {[env]: {clear: true}}}); if (r.ok) { CFG = r.data.config; toast('Chaves apagadas'); renderConfig(); } else toast(r.data.error || 'Erro', true); }
async function ctl(action, msg) { if (msg && !confirm(msg)) return; const r = await api('/api/control', {action}); toast(r.ok ? (r.data.message || 'OK') : (r.data.error || 'Erro'), !r.ok); await loadStatus(); if (['new_token', 'pause', 'resume'].includes(action)) await loadConfigTab(); }
$('savecfg').onclick = saveCfg;

/* ---------- execução ---------- */
function applyAdminUI() { $('runnow').hidden = !isAdmin; $('auto').hidden = !isAdmin; $('auto').innerHTML = ic('clock') + 'Auto 60s: ' + (auto ? 'ligado' : 'desligado'); $('auto').classList.toggle('good', auto); }
async function runNow(silent) {
  if (running) return; running = true; $('runnow').disabled = true; $('runnow').innerHTML = ic('bolt') + 'Executando...';
  const r = await api('/api/cron'); running = false; $('runnow').disabled = false; $('runnow').innerHTML = ic('bolt') + 'Rodar agora';
  if (!silent) { if (!r.ok) toast(r.data.error || 'Falha na rodada', true); else if (r.data.skipped) toast(r.data.skipped, true); else toast(`Rodada concluída · ${r.data.scanned} moedas analisadas`); }
  await loadStatus();
}
$('runnow').onclick = () => runNow(false);
$('refresh').onclick = () => { loadStatus(); loadMarket(); };
$('auto').onclick = () => { auto = !auto; try { localStorage.setItem('bot_auto', auto ? '1' : '0'); } catch (e) {} applyAdminUI(); toast(auto ? 'O robô rodará a cada 60 s enquanto esta página estiver aberta' : 'Auto desligado'); };
let rz = null; window.addEventListener('resize', () => { clearTimeout(rz); rz = setTimeout(() => { if (S && S.setup_done && tab === 'painel') drawChart(); }, 150); });
const origRoute = route; route = function () { origRoute(); if (S && S.setup_done) { if (tab === 'log') drawLog(); } };
setInterval(() => { if (document.visibilityState === 'visible') loadStatus(); }, 10000);
setInterval(() => { if (document.visibilityState === 'visible') loadMarket(); }, 30000);
setInterval(() => { if (auto && isAdmin && !running && document.visibilityState === 'visible' && S && S.setup_done) runNow(true); }, 60000);
const origSetTab = setTab; setTab = function (t) { origSetTab(t); if (t === 'log') drawLog(); };

(async () => {
  if (adminPw) { const r = await api('/api/auth/check'); isAdmin = r.ok; if (r.status === 401) { adminPw = ''; try { localStorage.removeItem('bot_admin'); } catch (e) {} } }
  applyAdminUI(); await loadStatus(); loadMarket();
})();
</script>
</body>
</html>
"""


# ============================== SERVIDOR ==============================
app = Flask(__name__)
_MCACHE = {"t": 0, "key": None, "rows": []}


@app.after_request
def no_cache(resp):
    if request.path.startswith("/api/"):
        resp.headers["Cache-Control"] = "no-store"
    return resp


def body():
    return request.get_json(silent=True) or {}


def err(msg, code=400):
    return jsonify({"error": msg}), code


@app.get("/")
def home():
    return redirect("/dashboard", code=302)


@app.get("/dashboard")
def dashboard():
    return Response(DASHBOARD_HTML, mimetype="text/html")


@app.get("/api/status")
def status():
    cfg = load_cfg()
    mode = request.args.get("mode")
    return jsonify(build_status(cfg, mode if mode in MODES else cfg["mode"]))


@app.get("/api/market")
def market():
    """Top moedas por volume (dados públicos da Binance) + resultado da última varredura do robô."""
    cfg = load_cfg()
    mode = cfg["mode"]
    key = (mode, cfg["top_n"], tuple(cfg["blacklist"]), tuple(cfg["whitelist"]))
    if _MCACHE["key"] != key or time.time() - _MCACHE["t"] > 15:
        try:
            ex = build_exchange(data_mode(mode), cfg, False)
            _MCACHE.update(t=time.time(), key=key, rows=universe_rows(ex, cfg))
        except Exception as e:
            return err(f"Não foi possível consultar a Binance: {str(e)[:200]}", 502)
    st = kv_get("tb:state:" + mode) or {}
    table, openp = st.get("scan_table", {}), st.get("positions", {})
    rows = []
    for i, r in enumerate(_MCACHE["rows"], 1):
        x = dict(r, rank=i, open=r["sym"] in openp)
        x.update(table.get(r["sym"], {}))
        rows.append(x)
    return jsonify({"mode": mode, "rows": rows, "scan_ts": st.get("scan_ts"), "timeframe": cfg["timeframe"]})


# ---------------------------- acesso ----------------------------
@app.post("/api/auth/setup")
def auth_setup():
    if auth_configured():
        return err("A senha de administrador já foi criada.", 403)
    if not storage_ok():
        return err("Conecte um banco de dados ao projeto (Postgres: defina DATABASE_URL) antes de criar a senha: ele guarda suas configurações.", 400)
    pw = str(body().get("password", ""))
    if len(pw) < 8:
        return err("A senha precisa ter pelo menos 8 caracteres.")
    salt = secrets.token_hex(16)
    kv_set("tb:auth", {"salt": salt, "hash": hash_pw(pw, salt)})
    cfg = load_cfg()
    cfg["cron_token"] = cfg["cron_token"] or secrets.token_urlsafe(24)
    save_cfg(cfg)
    return jsonify({"ok": True})


@app.get("/api/auth/check")
@admin_only
def auth_check():
    return jsonify({"ok": True})


# --------------------------- configuração ---------------------------
@app.get("/api/config")
@admin_only
def get_config():
    return jsonify({"config": public_cfg(load_cfg(), admin=True), "indicators": INDICATOR_SPEC})


@app.post("/api/config")
@admin_only
def post_config():
    if not storage_ok():
        return err("Conecte um banco de dados ao projeto (Postgres: defina DATABASE_URL) para salvar configurações.")
    cfg = load_cfg()
    old_mode = cfg["mode"]
    e = update_cfg(cfg, body())
    if e:
        return err(e)
    cfg["cron_token"] = cfg["cron_token"] or secrets.token_urlsafe(24)
    save_cfg(cfg)
    if cfg["mode"] != old_mode:
        add_event(cfg["mode"], "sistema", f"Modo alterado para {cfg['mode'].upper()}.")
    return jsonify({"config": public_cfg(cfg, admin=True), "indicators": INDICATOR_SPEC})


@app.post("/api/backtest")
@admin_only
def backtest():
    """Testa a estratégia (rascunho do painel) em candles históricos reais da Binance."""
    b = body()
    cfg = load_cfg()
    allowed = {k: v for k, v in (b.get("params") or {}).items()
               if k in NUM or k in ("trailing", "timeframe", "blacklist", "whitelist")}
    e = update_cfg(cfg, allowed)
    if e:
        return err(e)
    if "strategy" in b:
        try:
            cfg["strategy"] = clean_strategy(b["strategy"])
        except (ValueError, TypeError, KeyError, AttributeError) as ex:
            return err(f"Regras inválidas: {ex}")
    try:
        n = max(3, min(15, int(b.get("symbols", 8))))
        return jsonify(run_backtest(cfg, n))
    except Exception as ex:
        traceback.print_exc()
        return err("Falha no backtest: " + str(ex)[:220], 502)


@app.post("/api/test-connection")
@admin_only
def test_connection():
    env = body().get("env")
    if env not in ("testnet", "live"):
        return err("Ambiente inválido.")
    cfg = load_cfg()
    k, s = get_keys(cfg, env)
    if not (k and s):
        return err("Salve a chave e o secret deste ambiente primeiro.")
    try:
        ex = ccxt.binance({"apiKey": k, "secret": s, "enableRateLimit": True,
                           "options": {"defaultType": "spot", "adjustForTimeDifference": True}})
        if env == "testnet":
            ex.set_sandbox_mode(True)
        try:
            ex.load_time_difference()
        except Exception:
            pass
        bal = ex.fetch_balance()
        q = cfg["quote"]
        assets = sorted(((a, float(v)) for a, v in (bal.get("total") or {}).items() if v and float(v) > 0),
                        key=lambda x: -x[1])[:8]
        perms = None
        if env == "live":
            try:
                fn = getattr(ex, "sapiGetAccountApiRestrictions", None) or getattr(ex, "sapi_get_account_apirestrictions")
                r = fn()
                perms = {"leitura": r.get("enableReading"), "trade_spot": r.get("enableSpotAndMarginTrading"),
                         "saque": r.get("enableWithdrawals")}
            except Exception:
                perms = None
        return jsonify({"ok": True, "env": env, "quote": q,
                        "free": float((bal.get("free") or {}).get(q, 0) or 0),
                        "total": float((bal.get("total") or {}).get(q, 0) or 0),
                        "assets": assets, "permissions": perms})
    except Exception as ex_:
        msg = str(ex_)[:300]
        hint = ""
        low = msg.lower()
        if "restricted location" in low or "451" in low:
            hint = " (A Binance bloqueou a região do servidor. Confirme a região gru1 no vercel.json.)"
        elif "-2015" in low or "invalid api-key" in low:
            hint = " (Chave inválida, sem permissão, ou chave de outro ambiente: testnet e real usam chaves diferentes.)"
        return err("Falha na conexão: " + msg + hint, 502)


# ----------------------------- controles -----------------------------
@app.post("/api/control")
@admin_only
def control():
    b = body()
    action = b.get("action")
    cfg = load_cfg()
    mode = cfg["mode"]
    if action in ("pause", "resume"):
        cfg["enabled"] = action == "resume"
        save_cfg(cfg)
        add_event(mode, "sistema", "Robô retomado (novas entradas liberadas)." if cfg["enabled"]
                  else "Robô pausado: não abre novas posições (as abertas continuam protegidas).")
        return jsonify({"ok": True, "enabled": cfg["enabled"], "message": "Robô ativo." if cfg["enabled"] else "Robô pausado."})
    if action == "close_all":
        try:
            r = run_bot("close_all")
        except Exception as e:
            return err(str(e)[:250], 502)
        if "skipped" in r:
            return err(r["skipped"], 409)
        return jsonify({"ok": True, "message": f"{r['closed']} posição(ões) fechada(s)."})
    if action == "reset":
        st = kv_get("tb:state:" + mode) or {}
        if mode != "dry" and st.get("positions"):
            return err("Feche as posições abertas antes de zerar o histórico deste modo.")
        kv_set("tb:state:" + mode, default_state(cfg, mode))
        return jsonify({"ok": True, "message": "Histórico do modo atual zerado."})
    if action == "new_token":
        cfg["cron_token"] = secrets.token_urlsafe(24)
        save_cfg(cfg)
        return jsonify({"ok": True, "message": "Novo token gerado. Atualize a URL no agendador.", "token": cfg["cron_token"]})
    if action == "change_password":
        pw = str(b.get("password", ""))
        if env_admin_pw():
            return err("A senha está definida por variável de ambiente na Vercel (ADMIN_PASSWORD/CRON_SECRET). Altere por lá.")
        if len(pw) < 8:
            return err("A senha precisa ter pelo menos 8 caracteres.")
        salt = secrets.token_hex(16)
        kv_set("tb:auth", {"salt": salt, "hash": hash_pw(pw, salt)})
        return jsonify({"ok": True, "message": "Senha alterada."})
    return err("Ação desconhecida.")


# ------------------------------ agendador ------------------------------
def cron_ok():
    if admin_ok():
        return True
    tok = request.args.get("token", "")
    cfg = load_cfg()
    for valid in (cfg.get("cron_token"), os.environ.get("CRON_SECRET")):
        if tok and valid and hmac.compare_digest(tok, valid):
            return True
    if not auth_configured():  # instalação nova: libera apenas simulação
        return cfg["mode"] == "dry"
    return False


@app.get("/api/cron")
def cron():
    if not cron_ok():
        return err("Não autorizado. Use a URL com ?token= mostrada em Configurações.", 401)
    if not load_cfg()["setup_done"]:
        return jsonify({"skipped": "Configuração inicial pendente. Conclua o assistente no painel."})
    try:
        return jsonify(run_bot("run_once"))
    except Exception as e:
        return err(str(e)[:300], 500)
