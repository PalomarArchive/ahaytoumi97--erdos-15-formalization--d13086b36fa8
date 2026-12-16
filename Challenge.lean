/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Adam Haytoumi.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Erdős Problem 15: two reductions to the parity of the prime counting function

Let $p_n$ be the $n$-th prime. Erdős Problem 15
([erdosproblems.com/15](https://www.erdosproblems.com/15)) asks whether the series
$\sum_{n=1}^\infty (-1)^n n / p_n$ converges. That problem remains open. Tao [Ta23] proved that
the series converges under a strong form of the Hardy–Littlewood prime tuples conjecture.

The two theorems below are conditional. Write $\pi$ for the prime counting function and
$$E(x) = \sum_{2 \le m < x} (-1)^{\pi(m)}.$$
Each theorem says: if $E(x)$ satisfies a certain bound for all large $x$, then the series
converges. No bound of this kind is known.

- `erdos_15.variants.of_parity_bound_loglog`: the bound
  $E(x) = O(x / (\log\log x)^{1+\delta})$ for some $\delta > 0$ suffices. For $\delta = 0.1$
  this is the step of [Ta23] from its bound (3.1) to the convergence of the series.
- `erdos_15.variants.of_parity_bound`: the bound $|E(x)| \le x \varphi(x)$ suffices, where
  $\varphi \ge 0$ is nonincreasing and $\sum_m \varphi(m) / (m \log m)$ converges. [Ta23] does
  not state this general form.

The theorems have the names, the statements and the docstrings of two variants proposed for
`FormalConjectures/ErdosProblems/15.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
On 2026-12-16 that repository does not contain them yet. The statements use `open Filter Topology`
and `open Finset`, as the proposed variants do. This file omits the attribute
`@[category research solved, AMS 11]` of the variants, because formal-conjectures defines that
attribute. The docstrings mention `erdos_15`. This is the statement of Erdős Problem 15 in that
file, and it is the conclusion of both theorems below.

Notes on the Lean statements:

- Primes are indexed from $0$: `k.nth Nat.Prime` is $p_{k+1}$. So the term of index `k` in the
  conclusions is $(-1)^{k+1} (k+1) / p_{k+1}$.
- The conclusions say that the partial sums converge. They do not use `Summable`, which means
  unconditional convergence. The series $\sum_n n / p_n$ diverges.
- `m.primeCounting` is $\pi(m)$, the number of primes $p \le m$. `Ico 2 x` is the set of
  integers $m$ with $2 \le m < x$.
- The sum in (3.1) of [Ta23] is over $1 \le n \le x$. The sum $E(x)$ omits its terms $n = 1$
  and $n = x$. This changes the sum by at most $2$.
- The hypotheses on $E$ are for integers $x$, and only for all large $x$
  (`∀ᶠ x : ℕ in atTop`).
- In `of_parity_bound`, the terms of $\sum_m \varphi(m) / (m \log m)$ with $m = 0$ and $m = 1$
  are $0$, because $x / 0 = 0$ in Lean. All terms are nonnegative, so `Summable` means that
  the series converges.
- In `of_parity_bound_loglog`, the power is the real power, and $\log\log x > 0$ for
  $x \ge 3$. The constant $C$ is any real number. For $C \le 0$ the hypothesis cannot hold.

[Ta23] T. Tao, *The convergence of an alternating series of Erdős, assuming the
Hardy–Littlewood prime tuples conjecture*, Comm. Amer. Math. Soc. 4 (2024), 80–96.
[arXiv:2308.07205](https://arxiv.org/abs/2308.07205).
-/

@[expose] public section

namespace Erdos15

open Filter Topology

open Finset

/--
Let $\varphi \ge 0$ be nonincreasing with $\sum_m \varphi(m) / (m \log m) < \infty$. If
$$\Bigl|\sum_{2 \le m < x} (-1)^{\pi(m)}\Bigr| \le x \varphi(x)$$
for all large $x$, then the series of `erdos_15` converges. This is a general form of the
reduction to the bound (3.1) in [Ta23].
-/
theorem erdos_15.variants.of_parity_bound (φ : ℕ → ℝ) (hφ : Antitone φ) (hφ0 : ∀ m, 0 ≤ φ m)
    (hsum : Summable fun m : ℕ => φ m / (m * Real.log m))
    (hE : ∀ᶠ x : ℕ in atTop,
      |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting| ≤ x * φ x) :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l) := by
  sorry

/--
If
$$\sum_{2 \le m < x} (-1)^{\pi(m)} = O\Bigl(\frac{x}{(\log\log x)^{1+\delta}}\Bigr)$$
for some $\delta > 0$, then the series of `erdos_15` converges. This is the reduction of
[Ta23, Section 3] to the bound (3.1) there, which is the case $\delta = 0.1$.
-/
theorem erdos_15.variants.of_parity_bound_loglog (C δ : ℝ) (hδ : 0 < δ)
    (hE : ∀ᶠ x : ℕ in atTop, |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting| ≤
      C * x / Real.log (Real.log x) ^ (1 + δ)) :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l) := by
  sorry

end Erdos15
