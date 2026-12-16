"""Erdős Problem 15: numerical sanity checks.

    S_N = sum_{n <= N} (-1)^n n / p_n,   p_1 = 2.   Open: does S_N converge?

Notation: g_n = p_(n+1) - p_n, w_n = n / (p_n p_(n+1)), pi = prime counting function,
E(x) = sum_{2 <= m < x} (-1)^pi(m).

Checks (primes up to X, default 1e8, a few seconds):
  1. Pairing identity, exact rationals for N <= 400 and floats for all N:
         2 S_N = T_N - L_N - 1/2 - (-1)^(N+1) (N+1) / p_(N+1),
     T_N = sum_{n <= N} (-1)^n g_n w_n,  L_N = sum_{n <= N} (-1)^n / p_(n+1).
     Lean: Erdos15.two_mul_sum_eq, Erdos15.erdos_15_iff_gap_series.
  2. Block identity: sum_{2 <= m < p_(N+1)} (-1)^pi(m) f(pi(m)) = sum_{n <= N} (-1)^n g_n f(n).
     Lean: Erdos15.sum_parity_primeCounting.
  3. Partial sums: S_N, the smoothed sum (S_N + S_(N+1)) / 2 = (T_N - L_N) / 2 - 1/4, and
     E(x) against sqrt(x log x) (random-walk heuristic) and x / (log log x)^1.1 (the bound
     that suffices, Erdos15.erdos_15_of_parity_bound_loglog). Reported limit: -0.052161.
  4. Inputs of the Lean reduction Erdos15.erdos_15_of_parity_bound: Chebyshev
     (n log p_n <= (log 4 + 1) p_n), Bertrand (p_(n+1) <= 2 p_n) and the weight inequality
     |w_(n+1) - w_n| p_(n+1) <= 1 / p_(n+2) + n (p_(n+2) - p_n) / (p_n p_(n+2)).
  5. Said's series: (S_N + S_(N+1)) / 2 - (1/2) sum_{2 <= m < p_(N+1)} (-1)^pi(m) / (m log m)
     tends to a constant (relation (2.1) of arXiv:2308.07205; S_N itself still oscillates
     by n / p_n ~ 1 / log n).
  6. Parity of the number of primes in (n, n + lambda log x]: mean of (-1)^count against the
     Poisson value exp(-2 lambda) and the bound lambda^(-1/2) proved in arXiv:2308.07205
     under Hardy-Littlewood; window averages of (-1)^pi against sqrt(log x / H).
  7. Gap-weighted families: sum g_n / n^a (absolute, converges for a > 1 by Chebyshev),
     sum (-1)^n g_n / n^a and sum (-1)^n / (n^t g_n) (heuristic threshold 1/2).
  8. Gaps by index parity, and small gaps against the sieve bounds: at most 8 eta of the gaps
     are <= eta log x (Selberg sieve, Chung-Li 2013), or 4 eta with Bombieri-Vinogradov.
     The first gives the proved bound |E(x)| <= (31/32 + o(1)) x.
  9. Half-sifted windows. In the random sieve model of Banks-Ford-Tao, S_v counts the
     survivors in a window after deleting one random residue class for each prime <= v. For
     primes p beyond the window length, E binom(S_p, k) = (1 - k / p) E binom(S_p', k) (p' the
     previous prime), so E (-1)^(S_z) = P(S_w = 0) up to a negligible error when
     prod_{w < p <= z} (1 - 1/p) = 1/2. Checked in the model, and for the integers near x:
     mean (-1)^count against the share of windows with no w-rough number, where the w-rough
     numbers are twice as dense as the primes.
  10. Audit of the half-sifted bound. With w the largest prime such that
      theta := prod_{w < p <= z} (1 - 1/p) <= 1/2:
        E[(-1)^(S_z) | S_w = s] = Phi(s) := sum_k (-2)^k binom(s, k) prod_{w<p<=z} (1 - k/p)
      (exact, checked with rationals on a small model), 0 <= 1 - 2 theta < 1/w,
      |Phi(s) - (1 - 2 theta)^s| <= s^2 2^(s-1) / w, P(S_w = 0) <= 1 / E S_w + 2 / w, and
      so -err <= E (-1)^(S_z) <= 1 / (2 lambda) + err with err = (3 + 1.65 E 3^(S_w)) / w.
      Also, on a finite range, the classical inputs: prod_{p < L} (1 - 1/p) >= 1 / (2 log L),
      prod_{p <= r^3} (1 - 1/p)^(-1) <= 6 log r, and the pair bound
      2 sum_{h1 < h2 <= H} frakS({h1, h2}) <= H^2.
  11. Why macroscopic information cannot decide the problem. P' moves each even-indexed
      prime next to the previous prime: the counting function changes by at most 1
      everywhere, but the parity signal has mean near 1 and the series diverges. P''(eta)
      shrinks the odd-indexed gaps by the factor 1 - eta: mean near eta, while the parity
      correlation at long lags only moves to about mean^2. Last, a Cramer model conditioned
      on an even count in each block of length lambda / rho: its k-point functions agree
      with the unconditioned model up to a relative error of order k exp(-2 lambda), but the
      parity signal has mean tanh(lambda) / lambda.
  12. Signs across dyadic blocks. m_j is the mean of (-1)^pi over [2^j, 2^(j+1)); it is
      (-1)^pi(2^j) times a quantity that depends only on the primes inside the block. The
      table compares m_j with the random-walk scale sd_j = sqrt(j log 2 / 2^j), and the sum
      of the block contributions to Said's series with the sum of their absolute values.
      Two exact formulas: E(x) = x - 2 - 2 sum_{p < x} (x - p) (-1)^pi(p - 1), and the number
      of prime powers <= x has the parity of the number of pairs u < v with gcd(u, v) = 1
      and u v <= x.
  13. Rough integers (Theorem C). On [2^j, 2^(j+1)) keep the integers with no prime factor
      <= y_j = 2^(j / u_j^C), u_j = log(j log 2). q_n is the n-th such integer from 16 on,
      g_n = q_(n+1) - q_n, N_R the counting function. Exact identities:
         2 S_N = T_N - L_N - 1/q_1 + (-1)^N N / q_N,   S_N = sum_{n <= N} (-1)^n n / q_n,
         T_N = sum_{n < N} (-1)^n n g_n / (q_n q_(n+1))
             = sum_{q_1 <= m < q_N} (-1)^N_R(m) N_R(m) / (m (m + 1)),
      so the parity signal carries about (log log m)^C times the weight 1 / (m log m) of the
      prime case. Then: n / q_n increases at n when g_n < q_n / n (share of such n, and gaps
      equal to 2 by decade); smoothed partial sums of sum (-1)^n n / q_n and of the
      normalised series sum (-1)^n n / (q_n (log log q_n)^C); block means of the parity
      signal against 1 / sqrt(count). For C = 2 the thresholds are below 10 from 64 to 1e7:
      the set is periodic and the parity signal has the bias 1/15 of the integers prime to
      30 or 210, so this height says nothing about C >= 2. Two inputs of the sieve step: the
      Mertens ratio prod_{a <= p <= b} (1 - 1/p)^(-1) <= 2 log b / log a, and counts of
      tuples of rough integers against prod_{p <= y} (1 - nu(p) / p).

Usage: python3 test_erdos15.py [X]      (default X = 1e8; 4e9 needs about 20 GB)
"""

import sys
from fractions import Fraction
from itertools import product
from math import comb, exp, gcd, isqrt, log, sqrt, tanh

import numpy as np

REPORTED_LIMIT = -0.052161  # T. Oliveira e Silva, quoted in arXiv:2308.07205


def primes_upto(n):
    """All primes <= n, by an odd-only sieve."""
    sieve = np.ones((n + 1) // 2, dtype=bool)  # index i stands for 2 i + 1
    sieve[0] = False
    for i in range(1, int(n**0.5) // 2 + 1):
        if sieve[i]:
            q = 2 * i + 1
            sieve[q * q // 2 :: q] = False
    return np.concatenate(([2], 2 * np.nonzero(sieve)[0] + 1)).astype(np.int64)


def prime_indicator(lo, hi):
    """Boolean prime indicator on [lo, hi), for lo >= 2."""
    ind = np.ones(hi - lo, dtype=bool)
    for q in primes_upto(int(sqrt(hi)) + 1):
        start = max(q * q, (lo + q - 1) // q * q)
        ind[start - lo :: q] = False
    return ind


def rough_indicator(lo, hi, w):
    """Boolean indicator on [lo, hi) of the integers with no prime factor <= w, for lo > w."""
    ind = np.ones(hi - lo, dtype=bool)
    for q in primes_upto(w):
        ind[(lo + q - 1) // q * q - lo :: q] = False
    return ind


def sieve_model(z, lam, trials, rng):
    """Random sieve model: delete one uniform residue class mod p from a window of `length`
    integers for each prime p <= z, where length * prod_{p <= z} (1 - 1/p) is about lam.
    S_v counts the survivors of the primes <= v. w is the largest prime such that
    theta := prod_{w < p <= z} (1 - 1/p) <= 1/2. The primes <= length are simulated; the
    larger primes act on the law of S exactly (one survivor is deleted with probability S / p).
    """
    q = primes_upto(z)
    cum = np.cumprod(1 - 1 / q)
    length = round(lam / cum[-1])
    i_w = int(np.nonzero(cum[-1] / cum <= 0.5)[0][-1])
    w = int(q[i_w])
    assert w >= 2 * length
    alive = np.ones((trials, length), dtype=bool)
    h = np.arange(length)
    for p in q[q <= length]:
        alive &= (h[None, :] - rng.integers(0, p, size=(trials, 1))) % p != 0
    s = np.arange(length + 1)
    dist = np.bincount(alive.sum(axis=1), minlength=length + 1) / trials
    for p in q[q > length]:
        dist = dist * (1 - s / p) + np.append(dist[1:] * s[1:] / p, 0.0)
        if p == w:
            at_w = dist.copy()
    k = np.arange(13)
    big = q[i_w + 1 :].astype(np.float64)
    return {
        "bias": float(np.sum(dist * (-1.0) ** s)),  # E (-1)^(S_z)
        "empty": float(at_w[0]),  # P(S_w = 0)
        "mean_w": float(np.sum(at_w * s)),
        "exp3_w": float(np.sum(at_w * 3.0**s)),  # E 3^(S_w)
        "w": w,
        "theta": float(cum[-1] / cum[i_w]),
        "lam": float(length * cum[-1]),  # E S_z
        "Theta": np.array([np.prod(1 - j / big) for j in k]),  # prod_{w<p<=z} (1 - k/p)
    }


def exact_small_model():
    """The conditional identity with rationals: window {1..7}, primes 2, 3, 5 up to w = 5,
    primes 7, 11, 13, 17 above. Returns the largest defect of
    E[(-1)^(S_z) | S_w = s] = Phi(s) over s (it must be 0) and the values of s seen."""
    length, low, high = 7, [2, 3, 5], [7, 11, 13, 17]
    theta_k = [Fraction(1)] * (length + 1)
    for j in range(length + 1):
        for p in high:
            theta_k[j] *= Fraction(p - j, p)
    num, den = {}, {}
    for a_low in product(*[range(p) for p in low]):
        base = [h for h in range(1, length + 1) if all(h % p != a for p, a in zip(low, a_low))]
        tot = Fraction(0)
        for a_high in product(*[range(p) for p in high]):
            left = sum(1 for h in base if all(h % p != a for p, a in zip(high, a_high)))
            tot += (-1) ** left
        s = len(base)
        num[s] = num.get(s, 0) + tot / (7 * 11 * 13 * 17)
        den[s] = den.get(s, 0) + 1
    defect = Fraction(0)
    for s in num:
        phi = sum((-2) ** j * comb(s, j) * theta_k[j] for j in range(s + 1))
        defect = max(defect, abs(num[s] / den[s] - phi))
    return defect, sorted(num)


def check_exact_identities(p, n_max=400):
    """Checks 1 and 2 in exact arithmetic. `p[k]` is the (k+1)-th prime."""
    s = t = l = Fraction(0)
    for n in range(1, n_max + 1):
        pn, pn1 = int(p[n - 1]), int(p[n])
        sign = (-1) ** n
        s += Fraction(sign * n, pn)
        t += Fraction(sign * n * (pn1 - pn), pn * pn1)
        l += Fraction(sign, pn1)
        boundary = Fraction((-1) ** (n + 1) * (n + 1), pn1)
        assert 2 * s == t - l - Fraction(1, 2) - boundary, n
    # Block identity with f(n) = n^2 + 1, over 2 <= m < p_(N+1).
    f = lambda n: n * n + 1
    pi_m, lhs, k = 0, 0, 0
    for m in range(2, int(p[n_max])):
        if m == p[k]:
            pi_m, k = pi_m + 1, k + 1
        lhs += (-1) ** pi_m * f(pi_m)
    rhs = sum((-1) ** n * int(p[n] - p[n - 1]) * f(n) for n in range(1, n_max + 1))
    assert lhs == rhs
    print(f"1-2. pairing identity and block identity: exact for N <= {n_max}")


def rough_blocks(x_max, c_exp):
    """The rough integers of Theorem C in [16, x_max), and (j, y_j, count, length) per block.

    On [2^j, 2^(j+1)) the threshold is y_j = 2^(j / u_j^C) with u_j = log(j log 2).
    """
    parts, blocks = [], []
    for j in range(4, (x_max - 1).bit_length()):
        lo, hi = 2**j, min(2 ** (j + 1), x_max)
        y = 2.0 ** (j / log(j * log(2)) ** c_exp)
        ind = rough_indicator(lo, hi, int(y)) if y >= 2 else np.ones(hi - lo, dtype=bool)
        parts.append(np.nonzero(ind)[0] + lo)
        blocks.append((j, y, len(parts[-1]), hi - lo))
    return np.concatenate(parts), blocks


def check_rough_identities(rq, n_max=300):
    """Exact pairing and block identities for an increasing sequence q_1 < q_2 < ..."""
    q = [int(v) for v in rq[: n_max + 1]]  # q[n - 1] = q_n
    s = t = l = block = Fraction(0)  # t = T_n and l = L_n are sums over the indices < n
    for n in range(1, n_max + 1):
        term = Fraction((-1) ** n * n, q[n - 1])
        s += term
        assert 2 * s == t - l - Fraction(1, q[0]) + term, n
        t += term * (q[n] - q[n - 1]) / q[n]
        l += Fraction((-1) ** n, q[n])
        block += sum(Fraction((-1) ** n * n, m * (m + 1)) for m in range(q[n - 1], q[n]))
    assert block == t


def main():
    x_max = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**8
    if x_max < 10**5:
        sys.exit("X must be at least 1e5")
    p = primes_upto(x_max)
    big_n = len(p) - 2  # indices n = 1..big_n, so that p_(n+2) exists
    check_exact_identities(p)

    pf = p.astype(np.float64)
    n = np.arange(1, big_n + 1, dtype=np.float64)
    sign = np.where(np.arange(1, big_n + 1) % 2 == 0, 1.0, -1.0)
    p0, p1, p2 = pf[:big_n], pf[1 : big_n + 1], pf[2 : big_n + 2]  # p_n, p_(n+1), p_(n+2)
    g = p1 - p0
    w = n / (p0 * p1)

    s = np.cumsum(sign * n / p0)  # s[k-1] = S_k
    t = np.cumsum(sign * g * w)
    l = np.cumsum(sign / p1)
    e = np.cumsum(sign * g)  # e[k-1] = E(p_(k+1))
    defect = 2 * s - (t - l - 0.5 + sign * (n + 1) / p1)
    assert np.max(np.abs(defect)) < 1e-9
    smooth = 0.5 * (t - l) - 0.25
    print(f"     float pairing identity for N <= {big_n}: max defect {np.max(np.abs(defect)):.1e}")

    print("\n3. partial sums (x = p_N)")
    print("        x          N        S_N   (S_N+S_(N+1))/2       E(x)  E/sqrt(x log x)"
          "  x/(lglg x)^1.1")
    marks = [10**k for k in range(3, 12) if 10**k < x_max] + [x_max]
    for x in marks:
        k = min(int(np.searchsorted(p, x, side="right")) - 1, big_n - 1)
        xx = pf[k]
        print(f" {xx:10.3e} {k + 1:10d} {s[k]: .6f}   {smooth[k]: .8f}  {e[k]: 10.0f}"
              f"  {e[k] / sqrt(xx * log(xx)): .3f}          {xx / log(log(xx)) ** 1.1:.2e}")
    print(f"   reported limit {REPORTED_LIMIT}; heuristic error of the smoothed sum"
          f" ~ 1/sqrt(x log x) = {1 / sqrt(pf[-1] * log(pf[-1])):.1e}")
    assert abs(smooth[-1] - REPORTED_LIMIT) < 30 / sqrt(pf[-1] * log(pf[-1]))
    tail = slice(1229, None)  # x >= 1e4
    print(f"   max |E(x)| / x for x >= 1e4: {np.max(np.abs(e[tail]) / p1[tail]):.4f}"
          "   (trivial bound 1; proved: 31/32 + o(1), Chung-Li 2013, Alboiu 2015)")

    print("\n4. inputs of the Lean reduction")
    cheb = n * np.log(p0) / p0
    print(f"   max n log(p_n) / p_n = {cheb.max():.5f} at p_n = {int(p0[cheb.argmax()])}"
          f"   (need <= log 4 + 1 = {log(4) + 1:.5f} eventually)")
    assert np.all(p1 <= 2 * p0)
    lhs = np.abs((n + 1) / (p1 * p2) - w) * p1
    rhs = 1 / p2 + n * (p2 - p0) / (p0 * p2)
    assert np.all(lhs <= rhs * (1 + 1e-12))
    print("   Bertrand p_(n+1) <= 2 p_n and the weight inequality hold on the whole range")

    print("\n5. Said's series (window capped at 2e7)")
    cap = min(x_max, 2 * 10**7)
    ind = prime_indicator(2, cap)
    par = 1.0 - 2.0 * (np.cumsum(ind) & 1)  # (-1)^pi(m), m = 2..cap-1
    m = np.arange(2, cap, dtype=np.float64)
    said = np.cumsum(par / (m * np.log(m)))  # said[j] = sum over 2 <= m <= j + 2
    for x in [10**k for k in range(3, 9) if 10**k <= cap]:
        k = min(int(np.searchsorted(p, x, side="right")) - 1, big_n)  # p[k] = p_(k+1) <= x
        j = int(p[k]) - 3  # sum over 2 <= m < p_(k+1)
        print(f"   N = {k:8d}:  (S_N + S_(N+1)) / 2 - (1/2) Said(p_(N+1)) ="
              f" {smooth[k - 1] - 0.5 * said[j]: .6f}")

    print("\n6. parity of prime counts in short windows")
    for x, y in [(10**10, 4 * 10**6), (10**14, 4 * 10**6)]:
        lams = [0.5, 1, 2, 4, 8, 16]
        h_max = int(256 * log(x)) + 2
        ind = prime_indicator(x, x + y + h_max + 1)
        cnt = np.cumsum(ind)
        par = (1 - 2 * (cnt & 1)).astype(np.int64)
        dens = ind[:y].mean()
        print(f"   x = {x:.0e}, {y:.0e} starting points, sampling noise ~ {1 / sqrt(y * dens):.4f}")
        print("     lambda   mean (-1)^count   exp(-2 lambda)   lambda^(-1/2)   mean    variance")
        for lam in lams:
            h = round(lam * log(x))
            c = np.mean(par[:y] * par[h : h + y])
            k = cnt[h : h + y] - cnt[:y]
            print(f"     {lam:5.1f}     {c: .5f}        {exp(-2 * h * dens):.5f}"
                  f"          {lam ** -0.5:.3f}       {k.mean():6.3f}  {k.var():6.3f}")
        csum = np.concatenate(([0], np.cumsum(par)))
        for lam in [4, 16, 64, 256]:
            h = int(lam * log(x))
            avg = (csum[h : h + y] - csum[:y]) / h
            print(f"     H = {lam:3d} log x:  rms window average {sqrt(np.mean(avg**2)):.4f}"
                  f"   sqrt(log x / H) = {lam ** -0.5:.4f}")

    print("\n7. gap-weighted families (values at N = 1e3, 1e4, ... and at the end)")
    cps = [10**k for k in range(3, 12) if 10**k < big_n] + [big_n]
    row = lambda v: "  ".join(f"{v[k - 1]: .4f}" for k in cps)
    for a in [1.5, 1.1, 1.0]:
        print(f"   sum g_n / n^{a:<4}          : {row(np.cumsum(g / n**a))}")
    for a in [1.0, 0.75, 0.5, 0.25]:
        term = sign * g / n**a
        print(f"   sum (-1)^n g_n / n^{a:<4}   : {row(np.cumsum(term) - 0.5 * term)}")
    for th in [1.0, 0.75, 0.5, 0.25]:
        term = sign / (n**th * g)
        print(f"   sum (-1)^n / (n^{th:<4} g_n): {row(np.cumsum(term) - 0.5 * term)}")
    print("   (alternating rows are smoothed: average of consecutive partial sums)")

    print("\n8. gaps by index parity (last 2e6 gaps)")
    blk = slice(max(0, big_n - 2 * 10**6), big_n)
    idx = np.arange(1, big_n + 1)[blk]
    ratio = g[blk] / np.log(p0[blk])
    for par_n, name in [(0, "even n"), (1, "odd n ")]:
        mask = idx % 2 == par_n
        print(f"   {name}: mean g_n / log p_n = {ratio[mask].mean():.4f},"
              f" share of total length = {g[blk][mask].sum() / g[blk].sum():.5f}")
    print("     eta   share of gaps <= eta log p   1 - exp(-eta)   sieve bounds 4 eta, 8 eta")
    for eta in [0.0625, 0.125, 0.25, 0.5, 1.0]:
        share = np.mean(ratio <= eta)
        print(f"   {eta:6.4f}       {share:.4f}                 {1 - exp(-eta):.4f}"
              f"          {min(1.0, 4 * eta):.3f}  {min(1.0, 8 * eta):.3f}")
        assert share <= 4 * eta
    print("\n9. half-sifted windows")
    rng = np.random.default_rng(15)
    print("   random sieve model, z = 1e6 (the two columns use the same simulated small primes)")
    print("     lambda   E (-1)^(S_z)    P(S_w = 0)    E S_w    exp(-2 lambda)")
    models = {lam: sieve_model(10**6, lam, 40_000, rng) for lam in [0.5, 1, 2, 3, 4]}
    for lam, mo in models.items():
        print(f"     {lam:5.1f}    {mo['bias']: .3e}     {mo['empty']:.3e}   {mo['mean_w']:6.3f}"
              f"     {exp(-2 * lam):.3e}")
        assert abs(mo["bias"] - mo["empty"]) <= 0.05 * mo["empty"] + 1e-4
    for x, y in [(10**10, 4 * 10**6), (10**14, 4 * 10**6)]:
        h_max = int(4 * log(x)) + 2
        ind = prime_indicator(x, x + y + h_max + 1)
        dens = ind[:y].mean()
        q = primes_upto(int(x**0.4))
        w = int(q[np.argmin(np.abs(np.cumprod(1 - 1 / q) - 2 * dens))])
        rough = np.concatenate(([0], np.cumsum(rough_indicator(x, x + y + h_max + 1, w))))
        par = (1 - 2 * (np.cumsum(ind) & 1)).astype(np.int64)
        noise = 1 / sqrt(y * dens)
        print(f"   integers near x = {x:.0e}: w = {w}, sampling noise ~ {noise:.4f}")
        print("     lambda   mean (-1)^count   share of windows with no w-rough number")
        for lam in [0.5, 1, 1.5, 2, 3]:
            h = round(lam / dens)
            bias = np.mean(par[:y] * par[h : h + y])
            empty = np.mean(rough[h + 1 : h + 1 + y] == rough[1 : 1 + y])
            print(f"     {lam:5.1f}     {bias: .5f}          {empty:.5f}")
            assert abs(bias - empty) <= 5 * noise
    print("\n10. audit of the half-sifted bound")
    defect, sizes = exact_small_model()
    print(f"   exact model (window 1..7, w = 5, z = 17): values of S_w seen {sizes},"
          f" largest defect of E[(-1)^S_z | S_w] = Phi(S_w): {defect}")
    assert defect == 0
    mo = models[1]
    w, theta, big_theta = mo["w"], mo["theta"], mo["Theta"]
    print(f"   z = 1e6: w = {w}, 1 - 2 theta = {1 - 2 * theta:.3e}, 1 / w = {1 / w:.3e}")
    assert 0 <= 1 - 2 * theta < 1 / w
    worst = 0.0
    for s in range(1, 13):
        phi = sum((-2.0) ** j * comb(s, j) * big_theta[j] for j in range(s + 1))
        ratio = abs(phi - (1 - 2 * theta) ** s) / (s * s * 2.0 ** (s - 1) / w)
        worst = max(worst, ratio)
    print(f"   max over s <= 12 of |Phi(s) - (1 - 2 theta)^s| / (s^2 2^(s-1) / w) = {worst:.3f}")
    assert worst <= 1
    print("   (err is small only when w is much larger than E 3^(S_w); for z = 1e6 that"
          " means lambda <= 1)")
    print("     lambda   E (-1)^(S_z)   1 / (2 lambda)   P(S_w = 0)   1 / E S_w + 2 / w   err")
    for lam, mo in models.items():
        err = (3 + 1.65 * mo["exp3_w"]) / mo["w"]
        chebyshev = 1 / mo["mean_w"] + 2 / mo["w"]
        print(f"     {lam:5.1f}    {mo['bias']: .3e}      {1 / (2 * mo['lam']):.4f}"
              f"        {mo['empty']:.3e}       {chebyshev:.4f}        {err:.2e}")
        assert mo["empty"] <= chebyshev
        assert abs(mo["bias"] - mo["empty"]) <= err
        assert -err <= mo["bias"] <= 1 / (2 * mo["lam"]) + err

    # the three classical inputs of the audit, on a finite range
    q = primes_upto(8 * 10**6)
    inv = np.cumprod(q / (q - 1.0))  # prod_{p <= q[i]} (1 - 1/p)^(-1)
    big = q >= 293  # prod_{p < L} (1 - 1/p) >= 1 / (2 log L) for 300 <= L <= 8e6
    assert np.all(inv[big] <= 2 * np.log(q[big] + 1.0))
    deg = np.arange(7, 201)  # prod_{p <= r^3} (1 - 1/p)^(-1) <= 6 log r for 7 <= r <= 200
    assert np.all(inv[np.searchsorted(q, deg**3, side="right") - 1] <= 6 * np.log(deg))
    h_max = 20000  # pair bound 2 sum_{h1 < h2 <= H} frakS({h1, h2}) <= H^2
    odd = q[1:].astype(np.float64)
    twin = float(np.prod(1 - 1 / (odd - 1) ** 2))
    assert abs(twin - 0.6601618158) < 1e-7
    sing = np.zeros(h_max)
    sing[2::2] = 2 * twin  # frakS({0, d}) = 2 C_2 prod_{p | d, p > 2} (p - 1) / (p - 2), d even
    for pr in q[1:]:
        if pr >= h_max:
            break
        sing[pr::pr] *= (pr - 1) / (pr - 2)
    d = np.arange(h_max, dtype=np.float64)
    a_sum, b_sum = np.cumsum(sing), np.cumsum(d * sing)
    hh = np.arange(2, h_max + 1, dtype=np.float64)
    pair = 2 * (hh * a_sum[1:] - b_sum[1:])  # = 2 sum_{d < H} (H - d) frakS({0, d})
    bad = hh[pair > hh * hh]
    first_ok = 2 if len(bad) == 0 else int(bad[-1]) + 1
    model = hh * hh - hh * np.log(hh) + (1 - 0.5772156649 - log(2 * np.pi)) * hh
    print(f"   Mertens constants hold on 300 <= L <= 8e6 and 7 <= r <= 200; pair bound"
          f" 2 sum frakS <= H^2 holds for {first_ok} <= H <= {h_max}")
    print(f"   at H = {h_max}: 2 sum frakS = {pair[-1]:.1f},"
          f" H^2 - H log H + (1 - gamma - log 2 pi) H = {model[-1]:.1f}")
    assert first_ok <= 300 and abs(pair[-1] - model[-1]) < 0.01 * h_max

    print("\n11. why macroscopic information cannot decide the problem")
    odd_len = big_n - (big_n + 1) % 2  # p_1 .. p_(2M+1)
    base = p[:odd_len]

    def parity_mean_and_series(q):
        gaps = np.diff(q)
        k = np.arange(1, len(q) + 1)
        mean = float(np.sum(np.where(k[:-1] % 2 == 0, 1.0, -1.0) * gaps) / q[-1])
        term = np.where(k % 2 == 0, 1.0, -1.0) * k / q
        return mean, float(np.sum(term) - 0.5 * term[-1])

    def max_count_gap(q):
        # p_(i-1) < q_i <= p_i for all i, so the two counting functions differ by 0 or 1
        assert np.all(q <= base) and np.all(q[1:] > base[:-1])
        return int(np.any(q < base))

    def long_lag_correlation(q, lam=8):
        seg = min(2 * 10**6, int(q[-1]) // 2)
        lo = int(q[-1] - seg - (lam + 1) * log(q[-1]) - 10)
        ind = np.zeros(int(q[-1]) - lo + 1, dtype=np.int64)
        ind[q[q >= lo] - lo] = 1
        par = 1 - 2 * (np.cumsum(ind) & 1)
        lag = round(lam * log(q[-1]))
        return float(np.mean(par[:seg] * par[lag : lag + seg]))

    moved = base.copy()
    moved[1::2] = base[0:-1:2] + 1
    mean0, ser0 = parity_mean_and_series(base)
    mean1, ser1 = parity_mean_and_series(moved)
    print(f"   primes : mean of the parity signal {mean0: .5f}, smoothed series {ser0: .4f}")
    print(f"   P'     : mean of the parity signal {mean1: .5f}, smoothed series {ser1: .4f}"
          f" (grows like (1/2) log log x = {0.5 * log(log(base[-1])):.4f} + const),"
          f" max |pi' - pi| = {max_count_gap(moved)}")
    assert max_count_gap(moved) == 1 and mean1 > 0.9
    c0 = long_lag_correlation(base)
    for eta in (0.3, 0.1):
        shrunk = base.copy()
        shrunk[1::2] = base[1::2] - np.floor(eta * (base[1::2] - base[0:-1:2])).astype(np.int64)
        mean2, _ = parity_mean_and_series(shrunk)
        c2 = long_lag_correlation(shrunk)
        print(f"   P''({eta}): mean {mean2: .4f}, max |pi'' - pi| = {max_count_gap(shrunk)},"
              f" parity correlation at lag 8 log x: {c2: .4f} (primes {c0: .4f}),"
              f" mean^2 = {mean2 * mean2:.4f}")
        assert max_count_gap(shrunk) <= 1 and mean2 > 0.4 * eta
        assert base[-1] < 5 * 10**7 or abs(c2 - mean2**2) < 0.02
    rho = 0.05
    print("   Cramer model, density 0.05, even count in each block of length lambda / 0.05:")
    for lam in (4, 8):
        size = round(lam / rho)
        occ = rng.random((120_000, size)) < rho
        occ = occ[occ.sum(axis=1) % 2 == 0]
        mean = float((1 - 2 * (np.cumsum(occ, axis=1) & 1)).mean())
        beta = (1 - 2 * rho) ** size
        dens = rho * (1 - beta / (1 - 2 * rho)) / (1 + beta)
        dev = [(1 + (-1) ** j * beta / (1 - 2 * rho) ** j) / (1 + beta) * (rho / dens) ** j - 1
               for j in (2, 3, 6)]
        print(f"     lambda = {lam}: mean of the parity signal {mean:.4f}"
              f" (tanh(lambda) / lambda = {tanh(lam) / lam:.4f}); relative change of the"
              f" k-point function, k = 2, 3, 6: " + ", ".join(f"{d:.1e}" for d in dev))
        assert abs(mean - tanh(lam) / lam) < 0.02 and max(dev) < 20 * exp(-2 * lam)

    print("\n12. signs across dyadic blocks, and two exact formulas")
    e_at = np.concatenate(([0.0], e))  # e_at[k-1] = E(p_k)

    def parity_sum(x):  # E(x) and pi(x) for an integer x <= p[-2]
        k = int(np.searchsorted(p, x, side="right"))
        return e_at[k - 1] + (-1) ** k * (x - int(p[k - 1])), k

    j_top = int(np.log2(float(p[-2])))
    print("      j  (-1)^pi(2^j)      E(2^j)         m_j  m_j / sd_j  block of Said's series")
    said = []
    for j in range(10, j_top):
        (e_lo, k_lo), (e_hi, k_hi) = parity_sum(2**j), parity_sum(2 ** (j + 1))
        b = np.concatenate(([2.0**j], pf[k_lo:k_hi], [2.0 ** (j + 1)]))
        sgn = 1 - 2 * ((k_lo + np.arange(len(b) - 1)) & 1)
        assert np.sum(sgn * np.diff(b)) == e_hi - e_lo
        mid = (b[:-1] + b[1:]) / 2
        said.append(float(np.sum(sgn * np.diff(b) / (mid * np.log(mid)))))
        m_j, sd_j = (e_hi - e_lo) / 2**j, sqrt(j * log(2) / 2**j)
        print(f"     {j:2d}       {1 - 2 * (k_lo & 1):+d}       {e_lo: 10.0f}  {m_j: .3e}"
              f"     {m_j / sd_j: .2f}       {said[-1]: .3e}")
        assert abs(m_j) < 4 * sd_j
    print(f"   blocks 10 <= j < {j_top}: sum of |block| = {np.sum(np.abs(said)):.3e},"
          f" |sum of blocks| = {abs(np.sum(said)):.3e}")
    x, k = 2**j_top, parity_sum(2**j_top)[1]
    twisted = np.sum((x - pf[:k]) * np.where(np.arange(k) % 2 == 0, 1.0, -1.0))
    assert parity_sum(x)[0] == x - 2 - 2 * twisted
    lim = 20000
    prime_power = np.zeros(lim + 1, dtype=np.int64)
    for q in p[p <= lim]:
        v = int(q)
        while v <= lim:
            prime_power[v] = 1
            v *= int(q)
    pairs = np.zeros(lim + 1, dtype=np.int64)
    for u in range(1, isqrt(lim) + 1):
        for v in range(u + 1, lim // u + 1):
            if gcd(u, v) == 1:
                pairs[u * v] += 1
    assert not np.any((np.cumsum(prime_power) - np.cumsum(pairs)) % 2)
    print(f"   E(x) = x - 2 - 2 sum_(p < x) (x - p) (-1)^pi(p - 1) holds at x = 2^{j_top};"
          f" #prime powers <= x and #coprime pairs u < v, uv <= x agree mod 2 for x <= {lim}")
    print("\n13. rough integers (Theorem C): no prime factor <= y_j = 2^(j / u_j^C) on"
          " [2^j, 2^(j+1))")
    lim = 10**7
    for c_exp in (1.0, 2.0):
        rq, blocks = rough_blocks(lim, c_exp)
        check_rough_identities(rq)
        idx = np.arange(1, len(rq) + 1)
        rf, rn = rq.astype(np.float64), idx.astype(np.float64)
        rs = np.where(idx % 2 == 0, 1.0, -1.0)
        gap = np.diff(rf)
        s13 = np.cumsum(rs * rn / rf)  # s13[N - 1] = S_N
        t13 = np.concatenate(([0.0], np.cumsum(rs[:-1] * rn[:-1] * gap / (rf[:-1] * rf[1:]))))
        l13 = np.concatenate(([0.0], np.cumsum(rs[:-1] / rf[1:])))
        defect = np.max(np.abs(2 * s13 - (t13 - l13 - 1 / rf[0] + rs * rn / rf)))
        assert defect < 1e-9
        norm = np.cumsum(rs * rn / (rf * np.log(np.log(rf)) ** c_exp))
        smooth13, smooth_norm = (s13[:-1] + s13[1:]) / 2, (norm[:-1] + norm[1:]) / 2
        up = gap < rf[:-1] / rn[:-1]  # n / q_n increases at n
        twins = np.histogram(rf[:-1][gap == 2], bins=[10.0**d for d in range(1, 8)])[0]
        assert np.all(up[gap == 2]) and np.all(np.diff(twins) > 0)
        ys = [y for _, y, _, _ in blocks]
        print(f"   C = {c_exp:g}: {min(ys):.1f} <= y_j <= {max(ys):.1f}; {len(rq)} rough integers"
              f" in [16, 1e7); N_R(x) log x / x = {len(rq) * log(lim) / lim:.3f} at x = 1e7")
        print(f"     pairing and block identities: exact for N <= 300, float defect {defect:.0e};"
              f" share of n with g_n < q_n / n: {np.mean(up):.3f}")
        print("     n with g_n = 2 for q_n in [10^d, 10^(d+1)), d = 1..6: "
              + " ".join(str(int(v)) for v in twins))
        print("            x        N   smoothed sum (-1)^n n/q_n   with n/(q_n (lglg q_n)^C)")
        marks13 = []
        for d in range(3, 8):
            k = int(np.searchsorted(rq, 10**d)) - 2  # q_(k+1) and q_(k+2) are below 10^d
            marks13.append((smooth13[k], smooth_norm[k]))
            print(f"        {10.0**d:.0e} {k + 1:8d}        {smooth13[k]: .6f}"
                  f"                 {smooth_norm[k]: .6f}")
        k0, means = 0, []
        for j, y, cnt, length in blocks:
            b = np.concatenate(([2**j], rq[k0 : k0 + cnt], [2**j + length])).astype(np.float64)
            sgn = 1 - 2 * ((k0 + np.arange(cnt + 1)) & 1)
            means.append((j, float(np.sum(sgn * np.diff(b))) / length, 1 / sqrt(cnt), cnt / length))
            k0 += cnt
        last = [abs(a - b) for a, b in zip(marks13[-1], marks13[-2])]
        if c_exp == 1.0:
            print("     block means m_j / sd_j (sd_j = 1 / sqrt(count)), j = 10..22: "
                  + " ".join(f"{m / sd:+.2f}" for j, m, sd, _ in means if 10 <= j <= 22))
            print(f"     change of the smoothed sums from 1e6 to 1e7: {last[0]:.1e}, {last[1]:.1e}")
            assert all(abs(m) < 4 * sd for j, m, sd, _ in means if j >= 10) and max(last) < 1e-3
        else:
            bias = [m for j, m, _, _ in means if j >= 13]
            drift = 0.5 * means[-1][3] * bias[-1] * log(10)
            print(f"     y_j < 10 for j >= 6: R is periodic there (integers prime to 30 or to 210);"
                  f" block means {min(bias):+.5f} .. {max(bias):+.5f} (period mean -1/15)")
            print(f"     the smoothed sum moves by {last[0]:.4f} from 1e6 to 1e7, about"
                  f" |density * mean * log(10) / 2| = {abs(drift):.4f}: no stabilisation here")
            assert max(ys[2:]) < 10 and all(abs(abs(m) - 1 / 15) < 1e-3 for m in bias)
            assert abs(last[0] - abs(drift)) < 2e-3
    q = primes_upto(8 * 10**6)  # Mertens ratio: sup over primes a <= b <= 8e6
    cum = np.cumprod(q / (q - 1.0))  # prod_{p <= q} (1 - 1/p)^(-1)
    sup_b = np.maximum.accumulate((cum / np.log(q))[::-1])[::-1]
    ratio = sup_b * np.log(q) * q / ((q - 1.0) * cum)
    assert np.argmax(ratio) == 0 and abs(ratio[0] - 2) < 1e-12
    j, lo = 22, 2**22  # counts of tuples of rough integers in a block, C = 1
    y = 2.0 ** (j / log(j * log(2)))
    ind, s_par = rough_indicator(lo, 2 * lo + 8, int(y)), log(j * log(2))
    buchstab = exp(0.5772156649) * (1 + log(s_par - 1)) / s_par  # e^gamma omega(s), 2 <= s <= 3
    out = []
    for a_set in ((0,), (0, 2), (0, 2, 6), (0, 4, 6)):
        v = float(np.prod([1 - len({h % int(r) for h in a_set}) / int(r)
                           for r in primes_upto(int(y))]))
        count = int(np.sum(np.logical_and.reduce([ind[h : h + lo] for h in a_set])))
        out.append(f"{count / (lo * v):.4f}")
        assert abs(count / (lo * v) - buchstab ** len(a_set)) < 0.02
    print("   prod_(a <= p <= b) (1 - 1/p)^(-1) <= 2 log b / log a for primes a <= b <= 8e6"
          " (equality at a = b = 2)")
    print(f"   tuples of rough integers in [2^22, 2^23), y = {y:.1f}, s = log x / log y ="
          f" {s_par:.2f}: count / (Y V_A) for A = {{0}}, {{0,2}}, {{0,2,6}}, {{0,4,6}}: "
          + " ".join(out))
    print(f"     (the sieve product V_A is exact only for large s; here (e^gamma omega(s))^k ="
          f" {buchstab:.4f}, {buchstab**2:.4f}, {buchstab**3:.4f})")
    print("\nall assertions passed")


if __name__ == "__main__":
    main()
