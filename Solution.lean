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

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev

/-!
# Erdős Problem 15: the solution of `Challenge.lean`

This file proves `Erdos15.erdos_15.variants.of_parity_bound` and
`Erdos15.erdos_15.variants.of_parity_bound_loglog`, the two theorems of `Challenge.lean`. Let
$p_n$ be the $n$-th prime, let $\pi$ be the prime counting function and let
$E(x) = \sum_{2 \le m < x} (-1)^{\pi(m)}$. Both theorems are conditional: a bound for $E(x)$
implies that the series $\sum_{n=1}^\infty (-1)^n n / p_n$ of Erdős Problem 15 converges. The
problem remains open.

The proof has four parts.

1. `erdos_15.variants.iff_gap_series`: the series converges if and only if the gap series
   $\sum_n (-1)^n n (p_{n+1} - p_n) / (p_n p_{n+1})$ converges. This uses the identity (2.2)
   of [Ta23], the alternating series test and Chebyshev's bound for $\pi$.
2. `sum_parity_primeCounting`: the partial sums of the signed gaps $(-1)^n (p_{n+1} - p_n)$
   are the sums $E(p_{N+1})$.
3. `erdos_15.variants.of_parity_bound`: summation by parts in the gap series. The boundary
   term tends to $0$. The other terms are absolutely summable (`summable_abel_terms`). The
   bound for one term is `core_bound`. Its hypotheses come from Chebyshev's bound and
   Bertrand's postulate.
4. `erdos_15.variants.of_parity_bound_loglog`: the first theorem for
   $\varphi(m) = |C| / (\log\log \max(m, 16))^{1+\delta}$, and the convergence of
   $\sum_m 1 / (m \log m (\log\log m)^{1+\delta})$.

The proof does not use the prime number theorem.

The last part of the file proves a van der Corput inequality and the Bonferroni type inequality
of [Ta23, Lemma 3.1]. The two theorems of the Challenge do not use them.

The definition `primeGap` is a verbatim copy from
`FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `e7cc25ef7907e85531f9d50f775cf9f341359c46`. The statements of
`erdos_15.variants.iff_gap_series` and `sum_parity_primeCounting` use it. The two theorems of
the Challenge do not mention it.

[Ta23] T. Tao, *The convergence of an alternating series of Erdős, assuming the
Hardy–Littlewood prime tuples conjecture*, Comm. Amer. Math. Soc. 4 (2024), 80–96.
[arXiv:2308.07205](https://arxiv.org/abs/2308.07205).
-/

@[expose] public section

/--
The prime gap: the difference between the $n+1$-th and $n$-th prime.
-/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace Erdos15

open Filter Topology

open Finset

/- ## Reductions from [Ta23]

Tao [Ta23] has proved that the series of Erdős Problem 15 converges assuming a strong form of
the Hardy-Littlewood prime tuples conjecture. The statements below are unconditional steps of
that proof, or general forms of them. The primes are 0-indexed, as in `erdos_15` of
formal-conjectures: `k.nth Nat.Prime` is $p_{k+1}$ and `primeGap k` is $p_{k+2} - p_{k+1}$. The
docstrings use the 1-indexed notation $p_n$. -/

/- ### Equivalence with the gap series -/

/-- The prime gap as a difference of real numbers. -/
private theorem cast_primeGap (k : ℕ) :
    (primeGap k : ℝ) = (k + 1).nth Nat.Prime - k.nth Nat.Prime := by
  rw [primeGap, Nat.cast_sub (Nat.nth_monotone Nat.infinite_setOfPred_prime k.le_succ)]

/--
The pairing identity. Write $a_n = n / p_n$. Summing the identity (2.2) of [Ta23] over
$n \le N$ gives
$$2 \sum_{n \le N} (-1)^n a_n = \sum_{n \le N} (-1)^n \frac{n (p_{n+1} - p_n)}{p_n p_{n+1}}
  - \sum_{n \le N} \frac{(-1)^n}{p_{n+1}} - \frac{1}{2} - (-1)^{N+1} a_{N+1}.$$
-/
private theorem two_mul_sum_eq (N : ℕ) :
    2 * ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime) =
      ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * ((k + 1) * primeGap k) /
          (k.nth Nat.Prime * (k + 1).nth Nat.Prime)
        - ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) / ((k + 1).nth Nat.Prime)
        - 1 / 2 - (-1 : ℝ) ^ (N + 1) * (N + 1) / (N.nth Nat.Prime) := by
  induction N with
  | zero => norm_num [Nat.nth_prime_zero_eq_two]
  | succ N ih =>
    have h0 : (N.nth Nat.Prime : ℝ) ≠ 0 := mod_cast (Nat.prime_nth_prime N).ne_zero
    have h1 : ((N + 1).nth Nat.Prime : ℝ) ≠ 0 := mod_cast (Nat.prime_nth_prime (N + 1)).ne_zero
    rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_add, ih, cast_primeGap N]
    push_cast
    field_simp
    ring

/-- $\pi(p_n) = n$. -/
private theorem primeCounting_nth_prime (N : ℕ) :
    Nat.primeCounting (N.nth Nat.Prime) = N + 1 :=
  Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N

/-- $p_n \to \infty$. -/
private theorem tendsto_nth_prime_atTop :
    Tendsto (fun N : ℕ => (N.nth Nat.Prime : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

/-- $n / p_n \to 0$, from Chebyshev's upper bound for $\pi$. -/
private theorem tendsto_succ_div_nth_prime :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (N.nth Nat.Prime)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun N : ℕ => √(N.nth Nat.Prime : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_nth_prime_atTop
  have h1 : Tendsto (fun N : ℕ => Real.log 4 * (Real.log √(N.nth Nat.Prime : ℝ))⁻¹ +
      (√(N.nth Nat.Prime : ℝ))⁻¹) atTop (𝓝 0) := by
    have a := (Real.tendsto_log_atTop.comp hsqrt).inv_tendsto_atTop
    have b := hsqrt.inv_tendsto_atTop
    simpa using (a.const_mul (Real.log 4)).add b
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h1
  have hx : (1 : ℝ) < N.nth Nat.Prime := mod_cast (Nat.prime_nth_prime N).one_lt
  have hp0 : (0 : ℝ) < N.nth Nat.Prime := by linarith
  have hs0 : (0 : ℝ) < √(N.nth Nat.Prime : ℝ) := Real.sqrt_pos.mpr hp0
  have hl0 : 0 < Real.log √(N.nth Nat.Prime : ℝ) :=
    Real.log_pos (Real.lt_sqrt_of_sq_lt (by simpa using hx))
  have key := Chebyshev.pi_le_log4_mul_div hx
  rw [Nat.floor_natCast, primeCounting_nth_prime] at key
  push_cast at key
  rw [div_le_iff₀ hp0]
  calc (N : ℝ) + 1 ≤ Real.log 4 * N.nth Nat.Prime / Real.log √(N.nth Nat.Prime : ℝ)
        + √(N.nth Nat.Prime : ℝ) := key
    _ = (Real.log 4 * (Real.log √(N.nth Nat.Prime : ℝ))⁻¹ + (√(N.nth Nat.Prime : ℝ))⁻¹)
        * N.nth Nat.Prime := by
      have hsq : √(N.nth Nat.Prime : ℝ) * √(N.nth Nat.Prime : ℝ) = N.nth Nat.Prime :=
        Real.mul_self_sqrt hp0.le
      field_simp
      linear_combination (Real.log √(N.nth Nat.Prime : ℝ)) * hsq

/-- The boundary term of the pairing identity tends to $0$. -/
private theorem tendsto_boundary :
    Tendsto (fun N : ℕ => (-1 : ℝ) ^ (N + 1) * (N + 1) / (N.nth Nat.Prime)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun N => ?_) tendsto_succ_div_nth_prime
  have hp0 : (0 : ℝ) < N.nth Nat.Prime := mod_cast (Nat.prime_nth_prime N).pos
  rw [mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity)]

/-- $\sum_n (-1)^n / p_{n+1}$ converges, by the alternating series test. -/
private theorem tendsto_alternating_inv_nth_prime :
    ∃ L : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) / ((k + 1).nth Nat.Prime)) atTop (𝓝 L) := by
  have hanti : Antitone fun k : ℕ => 1 / ((k + 1).nth Nat.Prime : ℝ) := fun a b hab =>
    one_div_le_one_div_of_le (mod_cast (Nat.prime_nth_prime (a + 1)).pos)
      (mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.succ_le_succ hab))
  have h0 : Tendsto (fun k : ℕ => 1 / ((k + 1).nth Nat.Prime : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_nth_prime_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero h0
  refine ⟨-l, hl.neg.congr fun N => ?_⟩
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by ring

/--
The series of `erdos_15` converges if and only if the series
$$\sum_{n=1}^\infty (-1)^n \frac{n (p_{n+1} - p_n)}{p_n p_{n+1}}$$
converges. This follows from the identity (2.2) of [Ta23], the alternating series test for
$\sum_n (-1)^n / p_{n+1}$, and $n / p_n \to 0$.
-/
theorem erdos_15.variants.iff_gap_series :
    (∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l)) ↔
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) *
      ((k + 1) * primeGap k) / (k.nth Nat.Prime * (k + 1).nth Nat.Prime)) atTop (𝓝 l) := by
  obtain ⟨L, hL⟩ := tendsto_alternating_inv_nth_prime
  have hB := tendsto_boundary
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨2 * l + L + 1 / 2 + 0, ?_⟩
    refine ((((hl.const_mul 2).add hL).add_const (1 / 2)).add hB).congr fun N => ?_
    rw [two_mul_sum_eq N]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨(t - L - 1 / 2 - 0) / 2, ?_⟩
    refine ((((ht.sub hL).sub_const (1 / 2)).sub hB).div_const 2).congr fun N => ?_
    rw [← two_mul_sum_eq N]
    ring

/- ### Reduction to the parity of the prime counting function -/

/-- $\pi(m) = n$ for $p_n \le m < p_{n+1}$. -/
private theorem primeCounting_eq_of_mem_Ico {k m : ℕ} (h1 : k.nth Nat.Prime ≤ m)
    (h2 : m < (k + 1).nth Nat.Prime) : Nat.primeCounting m = k + 1 := by
  apply le_antisymm
  · calc Nat.primeCounting m = Nat.primeCounting' (m + 1) := rfl
      _ ≤ Nat.primeCounting' ((k + 1).nth Nat.Prime) := Nat.monotone_primeCounting' h2
      _ = k + 1 := Nat.primeCounting'_nth_eq (k + 1)
  · calc k + 1 = Nat.primeCounting (k.nth Nat.Prime) := (primeCounting_nth_prime k).symm
      _ ≤ Nat.primeCounting m := Nat.monotone_primeCounting h1

/--
The block identity. The sign $(-1)^{\pi(m)}$ is constant on each interval
$[p_n, p_{n+1})$, so for every $f$,
$$\sum_{2 \le m < p_{N+1}} (-1)^{\pi(m)} f(\pi(m))
  = \sum_{n \le N} (-1)^n (p_{n+1} - p_n) f(n).$$
For $f = 1$ the left-hand side is the sum $\sum_{2 \le m < x} (-1)^{\pi(m)}$ of the two
reductions below, at $x = p_{N+1}$.
-/
theorem sum_parity_primeCounting (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Ico 2 (N.nth Nat.Prime), (-1 : ℝ) ^ m.primeCounting * f m.primeCounting =
      ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * primeGap k * f (k + 1) := by
  induction N with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ N ih =>
    have h2 : 2 ≤ N.nth Nat.Prime := (Nat.prime_nth_prime N).two_le
    have hlt : N.nth Nat.Prime ≤ (N + 1).nth Nat.Prime :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ N)
    rw [sum_range_succ, ← ih, ← sum_Ico_consecutive _ h2 hlt]
    congr 1
    rw [sum_congr rfl fun m hm => by
      rw [primeCounting_eq_of_mem_Ico (mem_Ico.mp hm).1 (mem_Ico.mp hm).2]]
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, primeGap]
    ring

/-- Bertrand's postulate for consecutive primes. -/
private theorem nth_prime_succ_le_two_mul (k : ℕ) :
    (k + 1).nth Nat.Prime ≤ 2 * k.nth Nat.Prime := by
  obtain ⟨q, hq, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (k.nth Nat.Prime) (Nat.prime_nth_prime k).ne_zero
  refine le_trans ?_ hle
  by_contra h
  exact absurd (Nat.le_nth_of_lt_nth_succ (not_le.mp h) hq) (not_le.mpr hlt)

/-- The trivial bound $|\sum_{2 \le m < x} (-1)^{\pi(m)}| \le x$. -/
private theorem abs_sum_parity_le (x : ℕ) :
    |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting| ≤ x := by
  calc |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting|
      ≤ ∑ m ∈ Ico 2 x, |(-1 : ℝ) ^ m.primeCounting| := abs_sum_le_sum_abs _ _
    _ = ((x - 2 : ℕ) : ℝ) := by simp
    _ ≤ x := mod_cast Nat.sub_le x 2

/-- The blocks $[p_n, p_{n+1})$ partition $[2, p_{N+1})$. -/
private theorem sum_range_sum_Ico_nth_prime (F : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range N, ∑ m ∈ Ico (k.nth Nat.Prime) ((k + 1).nth Nat.Prime), F m =
      ∑ m ∈ Ico 2 (N.nth Nat.Prime), F m := by
  induction N with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_Ico_consecutive _ (Nat.prime_nth_prime N).two_le
      (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ N))]

/-- The weight $w_n = \frac{n}{p_n p_{n+1}}$ of the gap series. -/
private noncomputable def w (k : ℕ) : ℝ :=
  (k + 1) / (k.nth Nat.Prime * (k + 1).nth Nat.Prime)

/-- The signed gap $(-1)^n (p_{n+1} - p_n)$. -/
private noncomputable def c (k : ℕ) : ℝ :=
  (-1) ^ (k + 1) * primeGap k

/-- The partial sums of the signed gaps are the sums $\sum_{2 \le m < x} (-1)^{\pi(m)}$. -/
private theorem sum_c_eq (n : ℕ) :
    ∑ k ∈ range n, c k = ∑ m ∈ Ico 2 (n.nth Nat.Prime), (-1 : ℝ) ^ m.primeCounting := by
  simpa [c] using (sum_parity_primeCounting (fun _ => 1) n).symm

/-- Summation by parts for the gap series. -/
private theorem sum_w_mul_c (N : ℕ) :
    ∑ k ∈ range (N + 1), w k * c k =
      w N * ∑ k ∈ range (N + 1), c k -
        ∑ i ∈ range N, (w (i + 1) - w i) * ∑ k ∈ range (i + 1), c k := by
  simpa using sum_range_by_parts w c (N + 1)

/-- The terms of the gap series are the products $w_n c_n$. -/
private theorem gap_summand_eq (k : ℕ) :
    (-1 : ℝ) ^ (k + 1) * ((k + 1) * primeGap k) /
      (k.nth Nat.Prime * (k + 1).nth Nat.Prime) = w k * c k := by
  simp only [w, c]
  ring

/-- The boundary term of the summation by parts tends to $0$. -/
private theorem tendsto_w_mul_sum_c :
    Tendsto (fun N => w N * ∑ k ∈ range (N + 1), c k) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun N => ?_) tendsto_succ_div_nth_prime
  have hP : (0 : ℝ) < N.nth Nat.Prime := mod_cast (Nat.prime_nth_prime N).pos
  have hQ : (0 : ℝ) < (N + 1).nth Nat.Prime := mod_cast (Nat.prime_nth_prime (N + 1)).pos
  have hw : |w N| = (N + 1) / (N.nth Nat.Prime * (N + 1).nth Nat.Prime) := by
    rw [w, abs_of_nonneg (by positivity)]
  rw [norm_mul, sum_c_eq, Real.norm_eq_abs, Real.norm_eq_abs, hw]
  calc _ ≤ (N + 1) / (N.nth Nat.Prime * (N + 1).nth Nat.Prime) *
        ((N + 1).nth Nat.Prime : ℝ) :=
        mul_le_mul_of_nonneg_left (abs_sum_parity_le _) (by positivity)
    _ = (N + 1) / N.nth Nat.Prime := by field_simp

/-- Chebyshev's bound in the form $n \le (\log 4 + 1) p_n / \log p_n$ for large $n$. -/
private theorem eventually_succ_le :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) + 1 ≤
      (Real.log 4 + 1) * (k.nth Nat.Prime) / Real.log (k.nth Nat.Prime) := by
  filter_upwards [tendsto_nth_prime_atTop.eventually
    (Chebyshev.eventually_primeCounting_le one_pos)] with k hk
  rw [Nat.floor_natCast, primeCounting_nth_prime] at hk
  exact mod_cast hk

/--
The bound for one term of the summation by parts, for consecutive primes $P < Q < R$.
The two sums are over $[P, Q)$ and $[Q, R)$. The argument $\lfloor m / 2 \rfloor$ absorbs the
shift between $Q$, where the parity sum is bounded, and the block $[Q, R)$.
-/
private theorem core_bound (φ : ℕ → ℝ) (hφ : Antitone φ) (hφ0 : ∀ m, 0 ≤ φ m) {A : ℝ}
    (hA : 0 < A) {i P Q R : ℕ} (hP2 : 2 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (hQ2P : Q ≤ 2 * P) (hR2Q : R ≤ 2 * Q) (hiQ : i + 3 ≤ Q) {E : ℝ}
    (h1 : |E| ≤ Q * φ Q) (h2 : (i : ℝ) + 1 ≤ A * P / Real.log P)
    (h3 : (i : ℝ) + 3 ≤ A * R / Real.log R) :
    |(((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)) * E| ≤
      3 * A * ((∑ m ∈ Ico P Q, φ (m / 2) / (m * Real.log m)) +
        ∑ m ∈ Ico Q R, φ (m / 2) / (m * Real.log m)) +
      A * (φ (i + 3) / ((i + 3 : ℕ) * Real.log (i + 3 : ℕ))) := by
  have hp : (2 : ℝ) ≤ P := mod_cast hP2
  have hpq : (P : ℝ) < Q := mod_cast hPQ
  have hqr : (Q : ℝ) < R := mod_cast hQR
  have hq2p : (Q : ℝ) ≤ 2 * P := mod_cast hQ2P
  have hr2q : (R : ℝ) ≤ 2 * Q := mod_cast hR2Q
  have hp0 : (0 : ℝ) < P := by linarith
  have hq0 : (0 : ℝ) < Q := by linarith
  have hr0 : (0 : ℝ) < R := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hφQ : 0 ≤ φ Q := hφ0 Q
  have hi1 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  -- Step 1: the difference of consecutive weights
  have hD : (((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)) * Q =
      1 / R - ((i : ℝ) + 1) * (R - P) / (P * R) := by
    field_simp
    ring
  have hDabs : |((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)| * Q ≤
      1 / R + ((i : ℝ) + 1) * (R - P) / (P * R) := by
    have hEq : |((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)| * Q =
        |1 / R - ((i : ℝ) + 1) * (R - P) / (P * R)| := by
      rw [← hD, abs_mul, abs_of_pos hq0]
    rw [hEq]
    have a1 : (0 : ℝ) ≤ 1 / R := by positivity
    have a2 : (0 : ℝ) ≤ ((i : ℝ) + 1) * (R - P) / (P * R) :=
      div_nonneg (mul_nonneg hi1 (by linarith)) (by positivity)
    rw [abs_le]
    constructor <;> linarith
  -- Step 2: insert the bound on `E`
  have hstep2 : |(((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)) * E| ≤
      (1 / R + ((i : ℝ) + 1) * (R - P) / (P * R)) * φ Q := by
    rw [abs_mul]
    calc |((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)| * |E|
        ≤ |((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)| * (Q * φ Q) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)| * Q * φ Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDabs hφQ
  -- Step 3: Chebyshev
  have hstep3 : ((i : ℝ) + 1) * (R - P) / (P * R) ≤ A * (R - P) / (R * Real.log P) := by
    have h2' : ((i : ℝ) + 1) * Real.log P ≤ A * P := by rwa [le_div_iff₀ hlogP] at h2
    have hRP : (0 : ℝ) ≤ R - P := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h2' (mul_nonneg hRP hr0.le)]
  -- Step 4: every term of the two blocks is at least `κ`
  have hlog4 : Real.log 4 ≤ 2 * Real.log P := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp
    linarith
  have hblock : ∀ m ∈ Ico P R,
      φ Q / (R * (3 * Real.log P)) ≤ φ (m / 2) / (m * Real.log m) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Ico.mp hm
    have hmP : (P : ℝ) ≤ m := mod_cast hm1
    have hmR : (m : ℝ) ≤ R := mod_cast hm2.le
    have hm0 : (0 : ℝ) < m := by linarith
    have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
    have hlogmR : Real.log m ≤ 3 * Real.log P := by
      calc Real.log m ≤ Real.log (4 * P) := Real.log_le_log hm0 (by linarith)
        _ = Real.log 4 + Real.log P := Real.log_mul (by norm_num) hp0.ne'
        _ ≤ 3 * Real.log P := by linarith
    have hφm : φ Q ≤ φ (m / 2) := hφ (by omega)
    exact div_le_div₀ (hφ0 _) hφm (mul_pos hm0 hlogm)
      (mul_le_mul hmR hlogmR hlogm.le hr0.le)
  have hS1 : ((Q : ℝ) - P) * (φ Q / (R * (3 * Real.log P))) ≤
      ∑ m ∈ Ico P Q, φ (m / 2) / (m * Real.log m) := by
    have := card_nsmul_le_sum (Ico P Q) (fun m => φ (m / 2) / (m * Real.log m)) _
      (fun m hm => hblock m (mem_Ico.mpr ⟨(mem_Ico.mp hm).1, (mem_Ico.mp hm).2.trans hQR⟩))
    rwa [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hPQ.le] at this
  have hS2 : ((R : ℝ) - Q) * (φ Q / (R * (3 * Real.log P))) ≤
      ∑ m ∈ Ico Q R, φ (m / 2) / (m * Real.log m) := by
    have := card_nsmul_le_sum (Ico Q R) (fun m => φ (m / 2) / (m * Real.log m)) _
      (fun m hm => hblock m (mem_Ico.mpr ⟨hPQ.le.trans (mem_Ico.mp hm).1, (mem_Ico.mp hm).2⟩))
    rwa [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hQR.le] at this
  have hstep5 : A * (R - P) / (R * Real.log P) * φ Q =
      3 * A * (((R : ℝ) - P) * (φ Q / (R * (3 * Real.log P)))) := by
    field_simp
  -- Step 6: the term `φ Q / R`
  have hstep6 : 1 / R * φ Q ≤ A * (φ (i + 3) / ((i + 3 : ℕ) * Real.log (i + 3 : ℕ))) := by
    have hi3 : ((i + 3 : ℕ) : ℝ) ≤ Q := mod_cast hiQ
    have hi3' : (3 : ℝ) ≤ ((i + 3 : ℕ) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hlogi : 0 < Real.log ((i + 3 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hlogle : Real.log ((i + 3 : ℕ) : ℝ) ≤ Real.log R :=
      Real.log_le_log (by linarith) (by linarith)
    have h3' : ((i + 3 : ℕ) : ℝ) * Real.log R ≤ A * R := by
      have := h3
      rw [le_div_iff₀ hlogR] at this
      push_cast
      linarith
    have hden : ((i + 3 : ℕ) : ℝ) * Real.log ((i + 3 : ℕ) : ℝ) ≤ A * R :=
      (mul_le_mul_of_nonneg_left hlogle (by linarith)).trans h3'
    have hden0 : 0 < ((i + 3 : ℕ) : ℝ) * Real.log ((i + 3 : ℕ) : ℝ) :=
      mul_pos (by linarith) hlogi
    have hφi : φ Q ≤ φ (i + 3) := hφ hiQ
    have hinv : 1 / (R : ℝ) ≤ A / (((i + 3 : ℕ) : ℝ) * Real.log ((i + 3 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ hr0 hden0]
      linarith
    calc 1 / R * φ Q ≤ 1 / R * φ (i + 3) :=
          mul_le_mul_of_nonneg_left hφi (by positivity)
      _ ≤ A / (((i + 3 : ℕ) : ℝ) * Real.log ((i + 3 : ℕ) : ℝ)) * φ (i + 3) :=
          mul_le_mul_of_nonneg_right hinv (hφ0 _)
      _ = _ := by ring
  have hsumle : ((R : ℝ) - P) * (φ Q / (R * (3 * Real.log P))) ≤
      (∑ m ∈ Ico P Q, φ (m / 2) / (m * Real.log m)) +
        ∑ m ∈ Ico Q R, φ (m / 2) / (m * Real.log m) := by
    linarith
  calc |(((i : ℝ) + 2) / (Q * R) - ((i : ℝ) + 1) / (P * Q)) * E|
      ≤ (1 / R + ((i : ℝ) + 1) * (R - P) / (P * R)) * φ Q := hstep2
    _ = 1 / R * φ Q + ((i : ℝ) + 1) * (R - P) / (P * R) * φ Q := by ring
    _ ≤ A * (φ (i + 3) / ((i + 3 : ℕ) * Real.log (i + 3 : ℕ))) +
        A * (R - P) / (R * Real.log P) * φ Q :=
        add_le_add hstep6 (mul_le_mul_of_nonneg_right hstep3 hφQ)
    _ = A * (φ (i + 3) / ((i + 3 : ℕ) * Real.log (i + 3 : ℕ))) +
        3 * A * (((R : ℝ) - P) * (φ Q / (R * (3 * Real.log P)))) := by rw [hstep5]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hsumle (by positivity : (0 : ℝ) ≤ 3 * A)
        linarith

/-- The terms of the summation by parts are absolutely summable. -/
private theorem summable_abel_terms (φ : ℕ → ℝ) (hφ : Antitone φ) (hφ0 : ∀ m, 0 ≤ φ m)
    (hsum : Summable fun m : ℕ => φ m / (m * Real.log m))
    (hE : ∀ᶠ x : ℕ in atTop,
      |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting| ≤ x * φ x) :
    Summable fun i => (w (i + 1) - w i) * ∑ k ∈ range (i + 1), c k := by
  have hA : (0 : ℝ) < Real.log 4 + 1 := by positivity
  have hH0 : ∀ m : ℕ, 0 ≤ φ (m / 2) / (m * Real.log m) := fun m =>
    div_nonneg (hφ0 _) (mul_nonneg (Nat.cast_nonneg m) (Real.log_natCast_nonneg m))
  have hHsum : Summable fun m : ℕ => φ (m / 2) / (m * Real.log m) := by
    apply Summable.even_add_odd
    · refine Summable.of_norm_bounded_eventually_nat hsum ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk' : (2 : ℝ) ≤ k := mod_cast hk
      rw [Real.norm_of_nonneg (hH0 _), Nat.mul_div_cancel_left k two_pos]
      have hle : (k : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
        push_cast
        linarith
      exact div_le_div_of_nonneg_left (hφ0 k)
        (mul_pos (by linarith) (Real.log_pos (by linarith)))
        (mul_le_mul hle (Real.log_le_log (by linarith) hle) (Real.log_natCast_nonneg k)
          (Nat.cast_nonneg _))
    · refine Summable.of_norm_bounded_eventually_nat hsum ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk' : (2 : ℝ) ≤ k := mod_cast hk
      rw [Real.norm_of_nonneg (hH0 _), show (2 * k + 1) / 2 = k by omega]
      have hle : (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact div_le_div_of_nonneg_left (hφ0 k)
        (mul_pos (by linarith) (Real.log_pos (by linarith)))
        (mul_le_mul hle (Real.log_le_log (by linarith) hle) (Real.log_natCast_nonneg k)
          (Nat.cast_nonneg _))
  have hBsum : Summable fun i : ℕ =>
      ∑ m ∈ Ico (i.nth Nat.Prime) ((i + 1).nth Nat.Prime), φ (m / 2) / (m * Real.log m) := by
    refine summable_of_sum_range_le (fun i => sum_nonneg fun m _ => hH0 m)
      (c := ∑' m : ℕ, φ (m / 2) / (m * Real.log m)) fun n => ?_
    rw [sum_range_sum_Ico_nth_prime]
    exact hHsum.sum_le_tsum _ fun m _ => hH0 m
  have hmaj : Summable fun i : ℕ =>
      3 * (Real.log 4 + 1) *
        ((∑ m ∈ Ico (i.nth Nat.Prime) ((i + 1).nth Nat.Prime), φ (m / 2) / (m * Real.log m)) +
          ∑ m ∈ Ico ((i + 1).nth Nat.Prime) ((i + 2).nth Nat.Prime),
            φ (m / 2) / (m * Real.log m)) +
      (Real.log 4 + 1) * (φ (i + 3) / ((i + 3 : ℕ) * Real.log (i + 3 : ℕ))) :=
    ((hBsum.add ((summable_nat_add_iff 1).mpr hBsum)).mul_left _).add
      (((summable_nat_add_iff 3).mpr hsum).mul_left _)
  refine Summable.of_norm_bounded_eventually_nat hmaj ?_
  have hE' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.eventually hE
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hE', eventually_succ_le,
    (tendsto_add_atTop_nat 2).eventually eventually_succ_le] with i h1 h2 h3
  rw [Real.norm_eq_abs, sum_c_eq]
  have key := core_bound φ hφ hφ0 hA (i := i) (Nat.prime_nth_prime i).two_le
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i))
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (i + 1)))
    (nth_prime_succ_le_two_mul i) (nth_prime_succ_le_two_mul (i + 1))
    (by have := Nat.add_two_le_nth_prime (i + 1); omega) h1 h2
    (by push_cast at h3; linarith)
  convert key using 2
  simp only [w]
  push_cast
  ring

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
  rw [erdos_15.variants.iff_gap_series]
  have hs := (summable_abel_terms φ hφ hφ0 hsum hE).hasSum.tendsto_sum_nat
  refine ⟨0 - ∑' i, (w (i + 1) - w i) * ∑ k ∈ range (i + 1), c k, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (tendsto_w_mul_sum_c.sub hs).congr fun N => ?_
  rw [← sum_w_mul_c]
  exact sum_congr rfl fun k _ => (gap_summand_eq k).symm

/-- $\frac{1}{(x + 1) \log(x + 1)} \le \log\log(x + 1) - \log\log x$ for $x \ge 3$. -/
private theorem one_div_le_loglog_sub {x : ℝ} (hx : 3 ≤ x) :
    1 / ((x + 1) * Real.log (x + 1)) ≤
      Real.log (Real.log (x + 1)) - Real.log (Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlx1 : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have h1 : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (x + 1) / x by positivity)
    rw [Real.log_div (by positivity) hx0.ne', inv_div] at this
    have e : 1 - x / (x + 1) = 1 / (x + 1) := by
      field_simp
      ring
    linarith
  have h2 := Real.one_sub_inv_le_log_of_pos
    (show 0 < Real.log (x + 1) / Real.log x by positivity)
  rw [Real.log_div hlx1.ne' hlx.ne', inv_div] at h2
  have h3 : 1 / ((x + 1) * Real.log (x + 1)) ≤ 1 - Real.log x / Real.log (x + 1) := by
    have e : 1 - Real.log x / Real.log (x + 1) =
        (Real.log (x + 1) - Real.log x) / Real.log (x + 1) := by
      field_simp
    rw [e, ← div_div]
    exact div_le_div_of_nonneg_right h1 hlx1.le
  linarith

/-- $\delta (a - b) / a^{1 + \delta} \le b^{-\delta} - a^{-\delta}$ for $0 < b \le a$. -/
private theorem rpow_neg_sub_ge {a b δ : ℝ} (hb : 0 < b) (hab : b ≤ a) (hδ : 0 < δ) :
    δ * (a - b) / a ^ (1 + δ) ≤ b ^ (-δ) - a ^ (-δ) := by
  have ha : 0 < a := hb.trans_le hab
  have e1 : b ^ (-δ) = a ^ (-δ) * Real.exp (δ * (Real.log a - Real.log b)) := by
    rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos ha, ← Real.exp_add]
    congr 1
    ring
  have h1 : 1 - b / a ≤ Real.log a - Real.log b := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < a / b by positivity)
    rwa [Real.log_div ha.ne' hb.ne', inv_div] at this
  have h2 : 1 + δ * (1 - b / a) ≤ Real.exp (δ * (Real.log a - Real.log b)) := by
    have := Real.add_one_le_exp (δ * (Real.log a - Real.log b))
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le]
  have hapos : 0 < a ^ (-δ) := Real.rpow_pos_of_pos ha _
  have hpow : a ^ δ ≠ 0 := (Real.rpow_pos_of_pos ha δ).ne'
  have e2 : a ^ (1 + δ) = a * a ^ δ := by rw [Real.rpow_add ha, Real.rpow_one]
  have e3 : a ^ (-δ) = (a ^ δ)⁻¹ := Real.rpow_neg ha.le δ
  have h3 : a ^ (-δ) * (δ * (1 - b / a)) ≤
      a ^ (-δ) * Real.exp (δ * (Real.log a - Real.log b)) - a ^ (-δ) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hapos.le]
  have e4 : δ * (a - b) / a ^ (1 + δ) = a ^ (-δ) * (δ * (1 - b / a)) := by
    rw [e2, e3]
    field_simp
  rw [e4, e1]
  exact h3

/-- $\sum_m \frac{1}{m \log m (\log\log m)^{1+\delta}}$ converges for $\delta > 0$. -/
private theorem summable_one_div_mul_log_mul_loglog_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable fun m : ℕ =>
      1 / ((m : ℝ) * Real.log m * Real.log (Real.log m) ^ (1 + δ)) := by
  rw [← summable_nat_add_iff 4]
  have hu : ∀ x : ℝ, 3 ≤ x → 0 < Real.log (Real.log x) := by
    intro x hx
    apply Real.log_pos
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have key : ∀ n : ℕ, ∑ i ∈ range n, 1 / (((i + 4 : ℕ) : ℝ) * Real.log ((i + 4 : ℕ) : ℝ) *
      Real.log (Real.log ((i + 4 : ℕ) : ℝ)) ^ (1 + δ)) ≤
      1 / δ * (Real.log (Real.log 3) ^ (-δ) - Real.log (Real.log ((n : ℝ) + 3)) ^ (-δ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hx : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith
      have hb := hu _ hx
      have h1 := one_div_le_loglog_sub hx
      have e : (n : ℝ) + 3 + 1 = n + 4 := by ring
      rw [e] at h1
      have h1pos : 0 < 1 / (((n : ℝ) + 4) * Real.log ((n : ℝ) + 4)) := by
        have : 0 < Real.log ((n : ℝ) + 4) := Real.log_pos (by linarith)
        positivity
      have hab : Real.log (Real.log ((n : ℝ) + 3)) ≤ Real.log (Real.log ((n : ℝ) + 4)) := by
        linarith
      have h2 := rpow_neg_sub_ge hb hab hδ
      have ha : 0 < Real.log (Real.log ((n : ℝ) + 4)) := hb.trans_le hab
      have hapow : 0 < Real.log (Real.log ((n : ℝ) + 4)) ^ (1 + δ) := Real.rpow_pos_of_pos ha _
      have hstep : 1 / (((n : ℝ) + 4) * Real.log ((n : ℝ) + 4) *
          Real.log (Real.log ((n : ℝ) + 4)) ^ (1 + δ)) ≤
          1 / δ * (Real.log (Real.log ((n : ℝ) + 3)) ^ (-δ) -
            Real.log (Real.log ((n : ℝ) + 4)) ^ (-δ)) := by
        calc 1 / (((n : ℝ) + 4) * Real.log ((n : ℝ) + 4) *
              Real.log (Real.log ((n : ℝ) + 4)) ^ (1 + δ))
            = 1 / (((n : ℝ) + 4) * Real.log ((n : ℝ) + 4)) /
              Real.log (Real.log ((n : ℝ) + 4)) ^ (1 + δ) := by rw [div_div]
          _ ≤ (Real.log (Real.log ((n : ℝ) + 4)) - Real.log (Real.log ((n : ℝ) + 3))) /
              Real.log (Real.log ((n : ℝ) + 4)) ^ (1 + δ) :=
              div_le_div_of_nonneg_right h1 hapow.le
          _ = 1 / δ * (δ * (Real.log (Real.log ((n : ℝ) + 4)) -
              Real.log (Real.log ((n : ℝ) + 3))) /
              Real.log (Real.log ((n : ℝ) + 4)) ^ (1 + δ)) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [sum_range_succ]
      push_cast at ih ⊢
      have e2 : (n : ℝ) + 1 + 3 = n + 4 := by ring
      rw [e2]
      linarith
  refine summable_of_sum_range_le (c := 1 / δ * Real.log (Real.log 3) ^ (-δ))
    (fun n => ?_) (fun n => ?_)
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hl : 0 < Real.log ((n + 4 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hll := hu ((n + 4 : ℕ) : ℝ) (by linarith)
    have := Real.rpow_pos_of_pos hll (1 + δ)
    positivity
  · refine (key n).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h0 : 0 ≤ Real.log (Real.log ((n : ℝ) + 3)) ^ (-δ) :=
      (Real.rpow_pos_of_pos (hu _ (by linarith)) _).le
    have hδ' : 0 ≤ 1 / δ := by positivity
    nlinarith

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
  have h16 : ∀ m : ℕ, (16 : ℝ) ≤ ((max m 16 : ℕ) : ℝ) := fun m =>
    mod_cast le_max_right m 16
  have hl : ∀ x : ℝ, 16 ≤ x → 1 < Real.log x := by
    intro x hx
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hll : ∀ m : ℕ, 0 < Real.log (Real.log ((max m 16 : ℕ) : ℝ)) := fun m =>
    Real.log_pos (hl _ (h16 m))
  refine erdos_15.variants.of_parity_bound
    (fun m => |C| / Real.log (Real.log ((max m 16 : ℕ) : ℝ)) ^ (1 + δ)) ?_ ?_ ?_ ?_
  · intro a b hab
    have hcast : ((max a 16 : ℕ) : ℝ) ≤ ((max b 16 : ℕ) : ℝ) :=
      mod_cast max_le_max hab le_rfl
    have h1 : Real.log ((max a 16 : ℕ) : ℝ) ≤ Real.log ((max b 16 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith [h16 a]) hcast
    have h2 : Real.log (Real.log ((max a 16 : ℕ) : ℝ)) ≤
        Real.log (Real.log ((max b 16 : ℕ) : ℝ)) :=
      Real.log_le_log (by linarith [hl _ (h16 a)]) h1
    exact div_le_div_of_nonneg_left (abs_nonneg C) (Real.rpow_pos_of_pos (hll a) _)
      (Real.rpow_le_rpow (hll a).le h2 (by linarith))
  · intro m
    exact div_nonneg (abs_nonneg C) (Real.rpow_nonneg (hll m).le _)
  · refine Summable.of_norm_bounded_eventually_nat
      ((summable_one_div_mul_log_mul_loglog_rpow hδ).mul_left |C|) ?_
    filter_upwards [eventually_ge_atTop 16] with m hm
    have hm16 : (16 : ℝ) ≤ m := mod_cast hm
    have hlm : 0 < Real.log m := by linarith [hl _ hm16]
    have hpow : 0 < Real.log (Real.log m) ^ (1 + δ) :=
      Real.rpow_pos_of_pos (Real.log_pos (hl _ hm16)) _
    rw [max_eq_left hm, Real.norm_of_nonneg (by positivity)]
    apply le_of_eq
    field_simp
  · filter_upwards [hE, eventually_ge_atTop 16] with x hx hx16
    have hx16' : (16 : ℝ) ≤ x := mod_cast hx16
    have hpow : 0 < Real.log (Real.log x) ^ (1 + δ) :=
      Real.rpow_pos_of_pos (Real.log_pos (hl _ hx16')) _
    refine hx.trans ?_
    rw [max_eq_left hx16, mul_div_assoc', div_le_div_iff_of_pos_right hpow]
    nlinarith [le_abs_self C, (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]

/- ### The van der Corput and Bonferroni steps -/

/--
Approximate shift invariance. For a real sequence bounded by $1$,
$$\Bigl|\sum_{a \le m < b} \varepsilon(m) - \sum_{a \le m < b} \varepsilon(m + h)\Bigr|
  \le 2h.$$
-/
private theorem abs_sum_Ico_sub_sum_Ico_add_le (ε : ℕ → ℝ) (hε : ∀ m, |ε m| ≤ 1) {a b : ℕ}
    (hab : a ≤ b) (h : ℕ) :
    |∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h)| ≤ 2 * h := by
  have hF : ∀ n : ℕ, |∑ m ∈ Ico n (n + h), ε m| ≤ h := fun n =>
    calc |∑ m ∈ Ico n (n + h), ε m| ≤ ∑ m ∈ Ico n (n + h), |ε m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Ico n (n + h), (1 : ℝ) := sum_le_sum fun m _ => hε m
      _ = h := by simp
  rw [sum_Ico_add' ε a b h]
  have e1 : ∑ m ∈ Ico a b, ε m + ∑ m ∈ Ico b (b + h), ε m =
      ∑ m ∈ Ico a (a + h), ε m + ∑ m ∈ Ico (a + h) (b + h), ε m := by
    rw [sum_Ico_consecutive _ hab (Nat.le_add_right b h),
      sum_Ico_consecutive _ (Nat.le_add_right a h) (Nat.add_le_add_right hab h)]
  have h1 := abs_le.mp (hF a)
  have h2 := abs_le.mp (hF b)
  rw [abs_le]
  constructor <;> linarith

/--
The van der Corput inequality, in an explicit form. For a real sequence bounded by $1$ and
an integer $H \ge 1$,
$$\Bigl|\sum_{a \le m < b} \varepsilon(m)\Bigr| \le 2H + \frac{1}{H} \Bigl((b - a)
  \sum_{h, h' < H} \sum_{a \le m < b} \varepsilon(m + h) \varepsilon(m + h')\Bigr)^{1/2}.$$
[Ta23, Section 3] applies an inequality of this type to $\varepsilon(m) = (-1)^{\pi(m)}$.
For $h \le h'$ the product $\varepsilon(m + h) \varepsilon(m + h')$ is then
$(-1)^{\pi(m + h') - \pi(m + h)}$.
-/
theorem abs_sum_Ico_le_vanDerCorput (ε : ℕ → ℝ) (hε : ∀ m, |ε m| ≤ 1) {a b : ℕ} (hab : a ≤ b)
    {H : ℕ} (hH : 0 < H) :
    |∑ m ∈ Ico a b, ε m| ≤ 2 * H +
      √((b - a) * ∑ h ∈ range H, ∑ h' ∈ range H, ∑ m ∈ Ico a b, ε (m + h) * ε (m + h')) / H := by
  have hH' : (0 : ℝ) < H := mod_cast hH
  have hshift : ∀ h ∈ range H,
      |∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h)| ≤ 2 * H := fun h hh =>
    (abs_sum_Ico_sub_sum_Ico_add_le ε hε hab h).trans
      (mul_le_mul_of_nonneg_left (mod_cast (mem_range.mp hh).le) zero_le_two)
  have havg : |H * ∑ m ∈ Ico a b, ε m - ∑ h ∈ range H, ∑ m ∈ Ico a b, ε (m + h)| ≤
      H * (2 * H) := by
    have e : (H : ℝ) * ∑ m ∈ Ico a b, ε m - ∑ h ∈ range H, ∑ m ∈ Ico a b, ε (m + h) =
        ∑ h ∈ range H, (∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h)) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [e]
    calc |∑ h ∈ range H, (∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h))|
        ≤ ∑ h ∈ range H, |∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ range H, (2 * H : ℝ) := sum_le_sum hshift
      _ = H * (2 * H) := by simp
  have hCS : |∑ h ∈ range H, ∑ m ∈ Ico a b, ε (m + h)| ≤
      √((b - a) * ∑ h ∈ range H, ∑ h' ∈ range H, ∑ m ∈ Ico a b, ε (m + h) * ε (m + h')) := by
    rw [sum_comm]
    apply Real.abs_le_sqrt
    calc (∑ m ∈ Ico a b, ∑ h ∈ range H, ε (m + h)) ^ 2
        ≤ (#(Ico a b) : ℝ) * ∑ m ∈ Ico a b, (∑ h ∈ range H, ε (m + h)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (b - a) * ∑ h ∈ range H, ∑ h' ∈ range H, ∑ m ∈ Ico a b,
            ε (m + h) * ε (m + h') := by
          rw [Nat.card_Ico, Nat.cast_sub hab]
          congr 1
          simp_rw [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun h _ => sum_comm
  have key : (H : ℝ) * |∑ m ∈ Ico a b, ε m| ≤ H * (2 * H) +
      √((b - a) * ∑ h ∈ range H, ∑ h' ∈ range H, ∑ m ∈ Ico a b, ε (m + h) * ε (m + h')) := by
    have e : (H : ℝ) * |∑ m ∈ Ico a b, ε m| = |H * ∑ m ∈ Ico a b, ε m| := by
      rw [abs_mul, abs_of_pos hH']
    rw [e]
    have h1 := abs_le.mp havg
    have h2 := abs_le.mp hCS
    rw [abs_le]
    constructor <;> linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hH']
  linarith

/--
The remainder $R(N, r) = \sum_{k \le r} (-2)^k \binom{N}{k} - (-1)^N$ satisfies the
recursion $R(N + 1, r + 1) = R(N, r + 1) - 2 R(N, r)$.
-/
private theorem truncation_rec (N r : ℕ) :
    ∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * ((N + 1).choose k : ℝ) - (-1) ^ (N + 1) =
      (∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N) -
        2 * (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N) := by
  have e : ∀ k ∈ range (r + 1), (-2 : ℝ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℝ) =
      (-2 : ℝ) ^ (k + 1) * (N.choose (k + 1) : ℝ) -
        2 * ((-2 : ℝ) ^ k * (N.choose k : ℝ)) := by
    intro k _
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  have hrec : ∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * ((N + 1).choose k : ℝ) =
      ∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) -
        2 * ∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) := by
    rw [sum_range_succ' _ (r + 1),
      sum_range_succ' (fun k => (-2 : ℝ) ^ k * (N.choose k : ℝ)) (r + 1),
      sum_congr rfl e, sum_sub_distrib, mul_sum]
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one]
    ring
  rw [hrec, pow_succ]
  ring

/--
The Bonferroni type inequality of [Ta23, Lemma 3.1]. For nonnegative integers $N$ and $r$,
$$(-1)^N \le \sum_{k=0}^{r} (-2)^k \binom{N}{k}$$
when $r$ is even, and the reverse inequality holds when $r$ is odd.
-/
theorem neg_one_pow_mul_sum_sub_nonneg (N r : ℕ) :
    0 ≤ (-1 : ℝ) ^ r * (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * N.choose k - (-1) ^ N) := by
  induction N generalizing r with
  | zero => simp [sum_range_succ']
  | succ N ih =>
    cases r with
    | zero =>
      have h : (-1 : ℝ) ^ (N + 1) ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ (N + 1) with h | h <;> rw [h]
        norm_num
      simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, one_mul]
      linarith
    | succ r =>
      have h1 := ih (r + 1)
      have h2 := ih r
      rw [truncation_rec, mul_sub]
      have e : (-1 : ℝ) ^ (r + 1) *
            (2 * (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N)) =
          -(2 * ((-1 : ℝ) ^ r *
            (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N))) := by
        rw [pow_succ]
        ring
      rw [e]
      linarith

/--
A two-sided form of [Ta23, Lemma 3.1]. Truncating the binomial expansion of $(1 - 2)^N$
after the term $k = r$ changes it by at most $2^{r+1} \binom{N}{r+1}$.
-/
theorem abs_sum_neg_two_pow_mul_choose_sub_le (N r : ℕ) :
    |∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * N.choose k - (-1) ^ N| ≤
      2 ^ (r + 1) * N.choose (r + 1) := by
  induction N generalizing r with
  | zero => simp [sum_range_succ']
  | succ N ih =>
    cases r with
    | zero =>
      have h : |(1 : ℝ) - (-1) ^ (N + 1)| ≤ 2 := by
        rcases neg_one_pow_eq_or ℝ (N + 1) with h | h <;> rw [h] <;> norm_num
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, pow_one, Nat.choose_one_right, Nat.cast_add]
      linarith
    | succ r =>
      have hc : ((N + 1).choose (r + 1 + 1) : ℝ) = N.choose (r + 1) + N.choose (r + 1 + 1) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      have h1 := ih (r + 1)
      have h2 := ih r
      have habs := abs_sub
        (∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N)
        (2 * (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N))
      rw [abs_mul, abs_two] at habs
      rw [truncation_rec, hc, pow_succ 2 (r + 1)]
      rw [pow_succ 2 (r + 1)] at h1
      nlinarith [h1, h2, habs]

end Erdos15
