# Erdős Problem 15: two reductions to the parity of $\pi(m)$ in Lean 4

Let $p_n$ be the $n$-th prime. This repository proves two conditional theorems about the series
$\sum_{n \ge 1} (-1)^n n / p_n$ in Lean 4. Each theorem says that a bound for the sums
$\sum_{2 \le m < x} (-1)^{\pi(m)}$ implies that the series converges. The proofs are complete:
they have no `sorry`, no unproved assumption and no new axiom. They build with Lean v4.36.0 and
Mathlib v4.36.0 without errors or warnings.

> **These theorems do not solve Erdős Problem 15.** The problem asks whether the series
> converges. It remains open. Both theorems are conditional: their hypothesis is a bound that
> nobody has proved. The second theorem is a step of the conditional proof of Tao [Ta23], not a
> new result. See [Status](#status).

## The theorems

Let $\pi$ be the prime counting function, and let
$$E(x) = \sum_{2 \le m < x} (-1)^{\pi(m)}.$$

**Theorem 1.** Let $\varphi : \mathbb{N} \to [0, \infty)$ be a nonincreasing function such that
$\sum_m \varphi(m) / (m \log m)$ converges. If $|E(x)| \le x \varphi(x)$ for all large integers
$x$, then the series $\sum_{n=1}^\infty (-1)^n n / p_n$ converges.

**Theorem 2** ([Ta23], Section 3). Let $C$ and $\delta > 0$ be real numbers. If
$|E(x)| \le C x / (\log\log x)^{1+\delta}$ for all large integers $x$, then the series
$\sum_{n=1}^\infty (-1)^n n / p_n$ converges.

`Challenge.lean` states the two theorems:

```lean
theorem erdos_15.variants.of_parity_bound (φ : ℕ → ℝ) (hφ : Antitone φ) (hφ0 : ∀ m, 0 ≤ φ m)
    (hsum : Summable fun m : ℕ => φ m / (m * Real.log m))
    (hE : ∀ᶠ x : ℕ in atTop,
      |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting| ≤ x * φ x) :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l)

theorem erdos_15.variants.of_parity_bound_loglog (C δ : ℝ) (hδ : 0 < δ)
    (hE : ∀ᶠ x : ℕ in atTop, |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting| ≤
      C * x / Real.log (Real.log x) ^ (1 + δ)) :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l)
```

Their conclusion is the statement of `Erdos15.erdos_15` in
`FormalConjectures/ErdosProblems/15.lean` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `e7cc25ef7907e85531f9d50f775cf9f341359c46`. That file gives `erdos_15` the category
`research open`. The two theorems have the names, the statements and the docstrings of two
variants proposed for that file. On 2026-12-16 formal-conjectures does not contain them yet.

Notes:

- For $\delta = 0.1$ the hypothesis of Theorem 2 is the bound (3.1) of [Ta23]. Section 3 of
  [Ta23] begins with this step: by summation by parts, it suffices to prove (3.1). Then
  [Ta23] proves (3.1) under a strong form of the Hardy–Littlewood prime tuples conjecture. That
  part is not formalized here.
- Theorem 1 is a general form of the same step. [Ta23] does not state it. Theorem 2 is
  Theorem 1 for $\varphi(m) = |C| / (\log\log \max(m, 16))^{1+\delta}$.
- The sum in (3.1) is over $1 \le n \le x$. The sum $E(x)$ omits its terms $n = 1$ and $n = x$.
  The two sums differ by at most $2$. So the two forms of the hypothesis are equivalent, with
  other constants.
- Lean indexes the primes from $0$: `k.nth Nat.Prime` is $p_{k+1}$. So the term of index `k`
  in the conclusion is $(-1)^{k+1} (k+1) / p_{k+1}$.
- The conclusion says that the partial sums converge. It does not use `Summable`, which means
  unconditional convergence. The series $\sum_n n / p_n$ diverges.
- `m.primeCounting` is $\pi(m)$, the number of primes $p \le m$. `Ico 2 x` is the set of
  integers $m$ with $2 \le m < x$.
- In Lean $x / 0 = 0$ and $\log 0 = \log 1 = 0$. So the terms $m = 0$ and $m = 1$ of the series
  $\sum_m \varphi(m) / (m \log m)$ are $0$. All its terms are nonnegative, so `Summable` means
  that the series converges.
- In Theorem 2 the power is the real power, and $\log\log x > 0$ for $x \ge 3$. The constant
  $C$ is any real number. For $C \le 0$ the hypothesis cannot hold, because
  $E(x+1) - E(x) = \pm 1$.

## Layout

The layout follows the [Palomar](https://palomar-registry.org/) registry: a Challenge with the
statements, a Solution that proves them, and a Comparator configuration.

| File | Content |
| --- | --- |
| `Challenge.lean` | The two statements, with `sorry`. It imports only Mathlib. |
| `Solution.lean` | The same statements and their complete proofs. |
| `comparator.json` | The theorems to compare and the permitted axioms. |
| `formalization.yaml` | Metadata: authors, sources, AI use and review status. |
| `.github/workflows/palomar-preflight.yml` | Runs Palomar's submission checks on GitHub. It starts only by hand. |
| `paper/` | A manuscript and a numerical script. They are not part of the Challenge. See [The directory `paper/`](#the-directory-paper). |

## Status

Erdős Problem 15 ([erdosproblems.com/15](https://www.erdosproblems.com/15)) asks whether
$\sum_{n=1}^\infty (-1)^n n / p_n$ converges. As far as we know, the problem is open.
formal-conjectures states it as `Erdos15.erdos_15`, with the category `research open`. Tao
[Ta23] proved that the series converges under a quantitative form of the Hardy–Littlewood prime
tuples conjecture ([Ta23], Conjecture 1.3 and Theorem 1.4).

The theorems of this repository reduce the problem to a bound for $E(x)$. No bound of this kind
is known: by these theorems, such a bound would solve the problem.

**Prior formalizations.** On 2026-12-16 we searched for earlier formal proofs of these
statements and found none.

- Palomar registry: we listed all 2,893 results of its public API (revision 2859) and searched
  them for Problem 15, for arXiv:2308.07205 and for the subject. No entry is about Erdős
  Problem 15 or about these reductions.
- GitHub: we searched public code, issues and repositories. formal-conjectures states the
  problem without a proof. Its earlier version used `Summable` over the rationals, which is not
  the question of Erdős.
  [conjectures-io/conjectures-validator](https://github.com/conjectures-io/conjectures-validator/blob/main/docs/review-decisions/2026-08-05-erdos-15.md)
  records a Lean disproof of that earlier version.
- The closest work that we found is a comment in
  [grandchallenge/MATH-PROGRAMME#2523](https://github.com/grandchallenge/MATH-PROGRAMME/issues/2523).
  It reports Lean proofs of finite identities that pair consecutive terms of the series. It has
  no statement about convergence and no bound for $E(x)$.

The search covers public sources that these services index. It cannot exclude other work.

## Proof architecture

All names below are in the namespace `Erdos15` of `Solution.lean`. Write

$$g_n = p_{n+1} - p_n, \qquad w_n = \frac{n}{p_n p_{n+1}}, \qquad c_n = (-1)^n g_n.$$

Lean indexes from $0$: `primeGap k`, `w k` and `c k` are $g_{k+1}$, $w_{k+1}$ and $c_{k+1}$.
The *gap series* is $\sum_n w_n c_n = \sum_n (-1)^n n (p_{n+1} - p_n) / (p_n p_{n+1})$.

**Step 1: the gap series (`erdos_15.variants.iff_gap_series`).** The series of Erdős converges
if and only if the gap series converges.

For every $N \ge 0$ (`two_mul_sum_eq`),

$$2 \sum_{n \le N} (-1)^n \frac{n}{p_n} = \sum_{n \le N} w_n c_n
  - \sum_{n \le N} \frac{(-1)^n}{p_{n+1}} - \frac{1}{2} - (-1)^{N+1} \frac{N+1}{p_{N+1}}.$$

This is the sum of the identity (2.2) of [Ta23] over $n \le N$. The Lean proof is an induction
on $N$. The series $\sum_n (-1)^n / p_{n+1}$ converges by the alternating series test
(`tendsto_alternating_inv_nth_prime`). The last term tends to $0$ (`tendsto_boundary`), because
$n / p_n \to 0$ (`tendsto_succ_div_nth_prime`). This limit comes from Chebyshev's bound
$\pi(x) \le \log 4 \cdot x / \log \sqrt{x} + \sqrt{x}$ for $x > 1$ (Mathlib's
`Chebyshev.pi_le_log4_mul_div`) at $x = p_n$, where $\pi(p_n) = n$ (`primeCounting_nth_prime`).

**Step 2: the block identity (`sum_parity_primeCounting`).** If $p_n \le m < p_{n+1}$, then
$\pi(m) = n$ (`primeCounting_eq_of_mem_Ico`). So for every function $f$ and every $N \ge 0$,

$$\sum_{2 \le m < p_{N+1}} (-1)^{\pi(m)} f(\pi(m)) = \sum_{n \le N} (-1)^n g_n f(n).$$

The Lean proof is an induction on $N$. For $f = 1$ this gives
$\sum_{n \le N} c_n = E(p_{N+1})$ (`sum_c_eq`).

**Step 3: summation by parts (`sum_w_mul_c`).** By Mathlib's `Finset.sum_range_by_parts` and
Step 2, for every $N \ge 1$,

$$\sum_{n \le N} w_n c_n = w_N E(p_{N+1}) - \sum_{n < N} (w_{n+1} - w_n) E(p_{n+1}).$$

The first term tends to $0$ (`tendsto_w_mul_sum_c`). Indeed $|E(x)| \le x$ for every $x$
(`abs_sum_parity_le`), so $|w_N E(p_{N+1})| \le w_N p_{N+1} = N / p_N$. So the gap series
converges if the series $\sum_n (w_{n+1} - w_n) E(p_{n+1})$ converges absolutely. Steps 4 and 5
prove this under the hypotheses of Theorem 1.

**Step 4: the bound for one term (`core_bound`).** Let $\varphi : \mathbb{N} \to [0, \infty)$
be nonincreasing and let $A > 0$. Let $n \ge 1$ and $2 \le P < Q < R$ be natural numbers with
$Q \le 2P$, $R \le 2Q$ and $n + 2 \le Q$. Let $E$ be a real number with $|E| \le Q \varphi(Q)$.
Suppose that $n \le A P / \log P$ and $n + 2 \le A R / \log R$. Then

$$\left| \left( \frac{n+1}{QR} - \frac{n}{PQ} \right) E \right| \le 3A \sum_{P \le m < R}
  \frac{\varphi(\lfloor m/2 \rfloor)}{m \log m} + A \frac{\varphi(n+2)}{(n+2) \log (n+2)}.$$

Lean writes the sum as the sum over $P \le m < Q$ plus the sum over $Q \le m < R$.

Proof. We have

$$\left( \frac{n+1}{QR} - \frac{n}{PQ} \right) Q = \frac{1}{R} - \frac{n (R - P)}{PR}.$$

So the left-hand side of the claim is at most
$\varphi(Q) / R + n (R - P) \varphi(Q) / (PR)$.

- First term. Since $n + 2 \le Q$, we have $\varphi(Q) \le \varphi(n+2)$. Since $n + 2 \le R$,
  we have $(n+2) \log(n+2) \le (n+2) \log R \le AR$. So
  $\varphi(Q) / R \le A \varphi(n+2) / ((n+2) \log(n+2))$.
- Second term. Since $n \le A P / \log P$, we have
  $n (R - P) / (PR) \le A (R - P) / (R \log P)$. Let $P \le m < R$. Then $m \le R \le 4P$, so
  $\log m \le \log 4 + \log P \le 3 \log P$. Also $\lfloor m/2 \rfloor \le Q$, because
  $m < R \le 2Q$. So $\varphi(\lfloor m/2 \rfloor) \ge \varphi(Q)$, and
  $\varphi(Q) / (3 R \log P) \le \varphi(\lfloor m/2 \rfloor) / (m \log m)$. There are $R - P$
  such integers $m$. So the second term is at most $3A$ times the sum of the claim.

**Step 5: absolute convergence (`summable_abel_terms`).** Assume the hypotheses of Theorem 1,
and let $A = \log 4 + 1$. Apply Step 4 to $P = p_n$, $Q = p_{n+1}$, $R = p_{n+2}$ and
$E = E(p_{n+1})$. Then $(n+1)/(QR) - n/(PQ) = w_{n+1} - w_n$. The hypotheses of Step 4 hold for
all large $n$:

- $Q \le 2P$ and $R \le 2Q$ by Bertrand's postulate (`nth_prime_succ_le_two_mul`, from
  Mathlib's `Nat.exists_prime_lt_and_le_two_mul`);
- $n + 2 \le p_{n+1}$ (Mathlib's `Nat.add_two_le_nth_prime`);
- $|E(p_{n+1})| \le p_{n+1} \varphi(p_{n+1})$ for all large $n$, by the hypothesis of
  Theorem 1;
- $n \le A p_n / \log p_n$ for all large $n$ (`eventually_succ_le`). This is Chebyshev's bound
  $\pi(x) \le (\log 4 + 1) x / \log x$ for all large $x$ (Mathlib's
  `Chebyshev.eventually_primeCounting_le`) at $x = p_n$. The proof uses it for $n$ and for
  $n + 2$.

Let $B_n = \sum_{p_n \le m < p_{n+1}} \varphi(\lfloor m/2 \rfloor) / (m \log m)$. Then, for all
large $n$,

$$|(w_{n+1} - w_n) E(p_{n+1})| \le 3A (B_n + B_{n+1})
  + A \frac{\varphi(n+2)}{(n+2) \log(n+2)}.$$

The right-hand side is the term of a convergent series:

- The series $\sum_m \varphi(\lfloor m/2 \rfloor) / (m \log m)$ converges. For $k \ge 2$ its
  terms at $m = 2k$ and at $m = 2k + 1$ are at most $\varphi(k) / (k \log k)$.
- The intervals $[p_n, p_{n+1})$ are disjoint (`sum_range_sum_Ico_nth_prime`). So
  $\sum_n B_n$ converges.
- The series $\sum_n \varphi(n+2) / ((n+2) \log(n+2))$ converges by hypothesis.

**Theorem 1 (`erdos_15.variants.of_parity_bound`).** By Steps 3 and 5 the gap series
converges. By Step 1 the series of Erdős converges.

**Step 6: a convergent series (`summable_one_div_mul_log_mul_loglog_rpow`).** For $\delta > 0$
the series $\sum_m 1 / (m \log m (\log\log m)^{1+\delta})$ converges. The proof uses two
inequalities:

- $1 / ((x+1) \log(x+1)) \le \log\log(x+1) - \log\log x$ for $x \ge 3$
  (`one_div_le_loglog_sub`);
- $\delta (a - b) / a^{1+\delta} \le b^{-\delta} - a^{-\delta}$ for $0 < b \le a$
  (`rpow_neg_sub_ge`).

For $a = \log\log(n+4)$ and $b = \log\log(n+3)$ they give

$$\frac{1}{(n+4) \log(n+4) (\log\log(n+4))^{1+\delta}} \le \frac{1}{\delta}
  \left( (\log\log(n+3))^{-\delta} - (\log\log(n+4))^{-\delta} \right).$$

The right-hand sides telescope. So the partial sums of the series over $m \ge 4$ are at most
$(\log\log 3)^{-\delta} / \delta$.

**Theorem 2 (`erdos_15.variants.of_parity_bound_loglog`).** Apply Theorem 1 to
$\varphi(m) = |C| / (\log\log \max(m, 16))^{1+\delta}$. This function is nonnegative and
nonincreasing. For $m \ge 16$ the term $\varphi(m) / (m \log m)$ is $|C|$ times the term of the
series of Step 6. For $x \ge 16$ the hypothesis of Theorem 2 gives
$|E(x)| \le C x / (\log\log x)^{1+\delta} \le x \varphi(x)$.

**Other statements.** `Solution.lean` proves three more public statements. The two theorems do
not use them. [Ta23] uses the van der Corput $A$-process and its Lemma 3.1 in the proof of
(3.1).

- `abs_sum_Ico_le_vanDerCorput`, a van der Corput inequality. Let $\varepsilon$ be a real
  sequence with $|\varepsilon(m)| \le 1$ for all $m$, and let $a \le b$ and $H \ge 1$ be
  natural numbers. Then
  $$\Bigl| \sum_{a \le m < b} \varepsilon(m) \Bigr| \le 2H + \frac{1}{H} \Bigl( (b - a)
    \sum_{h, h' < H} \sum_{a \le m < b} \varepsilon(m + h) \varepsilon(m + h') \Bigr)^{1/2}.$$
- `neg_one_pow_mul_sum_sub_nonneg`, the Bonferroni type inequality of [Ta23], Lemma 3.1. For
  natural numbers $N$ and $r$,
  $(-1)^r \bigl( \sum_{k \le r} (-2)^k \binom{N}{k} - (-1)^N \bigr) \ge 0$.
- `abs_sum_neg_two_pow_mul_choose_sub_le`, a two-sided form:
  $\bigl| \sum_{k \le r} (-2)^k \binom{N}{k} - (-1)^N \bigr| \le 2^{r+1} \binom{N}{r+1}$.

### Differences from [Ta23]

| | [Ta23] | This repository |
| --- | --- | --- |
| Hypothesis | The bound (3.1), with the exponent $1.1$ | The exponent $1 + \delta$ for any $\delta > 0$ (Theorem 2), and a general nonincreasing $\varphi$ (Theorem 1) |
| From the bound to the series of Erdős | Summation by parts gives the convergence of $\sum_n (-1)^{\pi(n)} / (n \log n)$ (Question 1.2). Section 2 proves that Question 1.2 is equivalent to the question of Erdős (Question 1.1) | Summation by parts in the gap series. The gap series is equivalent to the series of Erdős by the identity (2.2) and the alternating series test |
| Results on primes | The prime number theorem (Section 2) | Chebyshev's bound and Bertrand's postulate |
| Proof of the bound (3.1) | Under Conjecture 1.3 | Not formalized |

### Map of `Solution.lean`

| Part | Declarations |
| --- | --- |
| Definition | `primeGap`, a verbatim copy from `FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean` of formal-conjectures |
| Equivalence with the gap series | `cast_primeGap`, `two_mul_sum_eq`, `primeCounting_nth_prime`, `tendsto_nth_prime_atTop`, `tendsto_succ_div_nth_prime`, `tendsto_boundary`, `tendsto_alternating_inv_nth_prime`, `erdos_15.variants.iff_gap_series` |
| Block identity and inputs on primes | `primeCounting_eq_of_mem_Ico`, `sum_parity_primeCounting`, `nth_prime_succ_le_two_mul`, `abs_sum_parity_le`, `sum_range_sum_Ico_nth_prime` |
| Summation by parts | `w`, `c`, `sum_c_eq`, `sum_w_mul_c`, `gap_summand_eq`, `tendsto_w_mul_sum_c`, `eventually_succ_le`, `core_bound`, `summable_abel_terms`, `erdos_15.variants.of_parity_bound` |
| The case of Theorem 2 | `one_div_le_loglog_sub`, `rpow_neg_sub_ge`, `summable_one_div_mul_log_mul_loglog_rpow`, `erdos_15.variants.of_parity_bound_loglog` |
| Van der Corput and Bonferroni | `abs_sum_Ico_sub_sum_Ico_add_le`, `abs_sum_Ico_le_vanDerCorput`, `truncation_rec`, `neg_one_pow_mul_sum_sub_nonneg`, `abs_sum_neg_two_pow_mul_choose_sub_le` |

Seven theorems are public: the two theorems of the Challenge, `erdos_15.variants.iff_gap_series`,
`sum_parity_primeCounting` and the three statements on van der Corput and Bonferroni. The other
23 theorems and the definitions `w` and `c` are `private`.

## Verify the proof locally

You need [elan](https://github.com/leanprover/elan). It installs the toolchain named in
`lean-toolchain`. Run these commands from the repository root.

```bash
lake exe cache get   # download the Mathlib build files
lake build           # build the Challenge and the Solution
```

`lake build` ends with `Build completed successfully` and prints no warning. The two `sorry` in
`Challenge.lean` are the intended statement holes. `lakefile.toml` turns off their warning in
that library only.

**Axioms.** List the axioms of the two theorems:

```bash
printf 'import Solution\n#print axioms Erdos15.erdos_15.variants.of_parity_bound\n#print axioms Erdos15.erdos_15.variants.of_parity_bound_loglog\n' > /tmp/Axioms15.lean
lake env lean /tmp/Axioms15.lean
```

The expected output is:

```text
'Erdos15.erdos_15.variants.of_parity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos15.erdos_15.variants.of_parity_bound_loglog' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard axioms of Lean and Mathlib. A proof that used `sorry` would also list
`sorryAx`. With `import Challenge` in place of `import Solution`, the output lists `sorryAx`,
because the Challenge has the statement holes.

**Comparator.** Check that `Solution.lean` proves the statements of `Challenge.lean`, with only
the permitted axioms of `comparator.json`:

```bash
lake comparator                            # Linux, in a bubblewrap sandbox
lake comparator --inadvisably-no-sandbox   # macOS, which has no bubblewrap
```

The expected last line is `Your solution is okay!`.

**Independent kernels.** Export the two theorems with their dependencies. Then replay the export
with con-ron, Lean's `leanchecker` and NanoDa, which ship with the Lean toolchain. The export
file has about 290 MB.

```bash
lake env leanexport Solution -- Erdos15.erdos_15.variants.of_parity_bound Erdos15.erdos_15.variants.of_parity_bound_loglog > /tmp/solution15.ndjson
lake env con-ron --jobs=2 --verified /tmp/solution15.ndjson
lake env leanchecker --from-export /tmp/solution15.ndjson
printf '{"use_stdin":false,"export_file_path":"/tmp/solution15.ndjson","permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":false,"num_threads":4,"nat_extension":true,"string_extension":true}\n' > /tmp/nanoda15.json
lake env nanoda_bin /tmp/nanoda15.json
```

Each command exits with code 0. con-ron prints `accepted ... declarations (--verified)`.
`leanchecker` prints `Lean default kernel accepts the solution`. NanoDa prints nothing.

## Soundness checks

On 2026-12-16, on macOS with Lean v4.36.0, the repository passed these checks. The Comparator
ran without its sandbox, which needs Linux. Palomar's preflight workflow has not run: the
repository was not on GitHub on that date.

- `lake --wfail build` reports no error and no warning.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for the two theorems and for
  the five other public theorems of `Solution.lean`.
- The elaborated statements of the two theorems are the same in `Challenge` and in `Solution`.
  We compared their output with `pp.all`.
- The conclusion of each of the two theorems and the statement of `Erdos15.erdos_15`, copied
  from formal-conjectures at the commit above, are the same Lean expression.
- The 73 constants of `Solution.lean`, auxiliary ones included, are 70 theorems and 3
  definitions. None is an `axiom`, `opaque`, `unsafe` or `partial` declaration. Their
  dependency closure of 45,711 constants reaches only the three axioms above.
- No module in the import closure of `Solution` has `PNT` or `PrimeNumberTheorem` in its name.
- `lake comparator --inadvisably-no-sandbox` accepts the solution.
- con-ron accepts the 43,803 declarations of the Solution export in `--verified` mode. NanoDa
  and `leanchecker --from-export` accept it too.
- `leanchecker` replays `Challenge` and `Solution` from their `.olean` files, one module per
  call.
- Palomar's source requirements hold. Every `.lean` file begins with `module` and has at most
  10,000 lines. `Challenge.lean` has 109 lines and imports only Mathlib.
- `Solution.lean` contains no `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `set_option`,
  `native_decide`, `implemented_by`, `extern`, meta code, notation or instance. Its only
  attribute is `@[expose]` on the public section.
- The two theorems, with their docstrings, are the same text in `Challenge.lean` and in
  `Solution.lean`. The definition `primeGap`, with its docstring, is the same text as in
  formal-conjectures at the commit above. We compared them with `diff` and `cmp`.

## The directory `paper/`

`paper/` holds a manuscript and a script. They are not part of the Challenge, and the Lean
proofs do not depend on them.

| File | Content |
| --- | --- |
| `erdos15_paper.pdf`, `erdos15_paper.tex` | *The alternating prime series of Erdős under Kuperberg's conjecture, and an unconditional analogue for rough integers*, 31 pages |
| `test_erdos15.py` | The numerical checks of Section 6.2 of the manuscript. It needs Python 3 and NumPy. |

> **The manuscript is not peer reviewed, and most of it is not formally verified.** Its
> Theorems B, C and C′ were derived with an AI system and reviewed only by AI systems. The sieve
> lemma of its Section 5 (Lemma 5.2) is newer than these reviews. No human
> expert has checked its Sections 3 to 5, which contain their proofs. Section 1.7 of the
> manuscript says so. Treat these theorems as unverified claims. The only formalized statements
> are the statements of its Section 2 in the table below, for the primes.

Section 2.6 of the manuscript gives this correspondence with `Solution.lean`:

| Manuscript | Name in `Solution.lean` |
| --- | --- |
| Identity (2.2), for the primes | `two_mul_sum_eq` |
| Proposition 2.3, for the primes | `erdos_15.variants.iff_gap_series` |
| Lemma 2.4, for the primes | `sum_parity_primeCounting` |
| Proposition 2.6 (a) | `erdos_15.variants.of_parity_bound` |
| Proposition 2.6 (a), last assertion | `erdos_15.variants.of_parity_bound_loglog` |
| Lemma 2.7 | `abs_sum_Ico_le_vanDerCorput` |
| Lemma 2.9 (a) | `neg_one_pow_mul_sum_sub_nonneg` |
| Lemma 2.9 (b) | `abs_sum_neg_two_pow_mul_choose_sub_le` |

`two_mul_sum_eq`, `erdos_15.variants.iff_gap_series` and `sum_parity_primeCounting` write the
gap $p_{n+1} - p_n$ as `primeGap`.

## Provenance and AI use

Adam Haytoumi directed the work. An AI agent in Claude Code, Claude Fable 5.2 (Anthropic), did
the mathematical work and the Lean work. It read [Ta23], chose the statements, wrote the Lean
statements and proofs on Lean v4.33.1, ported them to Lean v4.36.0 and prepared this
repository. It also wrote the manuscript and the script in `paper/`. Claude Opus 5.5 (Anthropic)
later revised the manuscript, with a new proof of the sieve lemma of Section 5, and made the
search for prior formalizations. The Lean kernel and the
checkers above verified the proofs of `Solution.lean`. No human has independently reviewed the
mathematics. `formalization.yaml` records the same information.

## References

[Ta23] T. Tao, *The convergence of an alternating series of Erdős, assuming the
Hardy–Littlewood prime tuples conjecture*, Communications of the American Mathematical Society
4 (2024), 80–96, [doi:10.1090/cams/29](https://doi.org/10.1090/cams/29),
[arXiv:2308.07205](https://arxiv.org/abs/2308.07205). The numbers of statements and equations
follow the published version.

## License

Apache License 2.0, see [`LICENSE`](LICENSE). The conclusion of the two theorems is the
statement of `erdos_15` in formal-conjectures, Copyright 2026 The Formal Conjectures Authors.
The definition `primeGap` in `Solution.lean` comes from formal-conjectures, Copyright 2025 The
Formal Conjectures Authors. Both are under the Apache License 2.0.
