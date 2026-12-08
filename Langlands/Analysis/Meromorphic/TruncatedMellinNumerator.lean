import Mathlib.Analysis.MellinTransform

/-! # Taylor subtraction for a truncated Mellin transform -/

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

namespace Langlands.TruncatedMellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {N : ℕ} {f : ℝ → E} {a : Fin N → E} {C : ℝ}

/-- The order-`N` Taylor remainder restricted to `(0, 1]`. -/
def remainder (f : ℝ → E) (a : Fin N → E) : ℝ → E :=
  (Ioc 0 1).indicator fun t => f t - ∑ j : Fin N, (t : ℂ) ^ j.val • a j

/-- The product of the possible pole factors of the first `N` Taylor terms. -/
def denominator (N : ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin N, (s + (j.val : ℂ))

/-- The truncated Mellin transform with its first `N` possible poles cleared. -/
def numerator (f : ℝ → E) (a : Fin N → E) (s : ℂ) : E :=
  denominator N s • mellin (remainder f a) s +
    ∑ j : Fin N, (∏ i ∈ Finset.univ.erase j, (s + (i.val : ℂ))) • a j

private theorem remainder_isBigO_atTop (f : ℝ → E) (a : Fin N → E) (b : ℝ) :
    remainder f a =O[atTop] (fun t : ℝ => t ^ (-b)) := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht' : t ∉ Ioc (0 : ℝ) 1 := fun h => ht.not_ge h.2
  simp [remainder, ht']

private theorem remainder_isBigO_atZero
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖remainder f a t‖ ≤ C * t ^ N) :
    remainder f a =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-(N : ℝ)))) := by
  apply IsBigO.of_bound C
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hlt] with t hp ht
  have hp' : 0 ≤ t := (mem_Ioi.mp hp).le
  simpa only [neg_neg, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp' N)]
    using hbound t ⟨hp, ht.le⟩

/-- The Taylor remainder has a convergent Mellin transform on `re s > -N`. -/
theorem remainder_mellinConvergent
    (hlocal : LocallyIntegrableOn (remainder f a) (Ioi 0))
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖remainder f a t‖ ≤ C * t ^ N)
    {s : ℂ} (hs : -(N : ℝ) < s.re) : MellinConvergent (remainder f a) s :=
  mellinConvergent_of_isBigO_rpow hlocal (remainder_isBigO_atTop f a (s.re + 1))
    (lt_add_one _) (remainder_isBigO_atZero hbound) hs

/-- The Taylor remainder has a holomorphic Mellin transform on `re s > -N`. -/
theorem differentiableOn_mellin_remainder
    (hlocal : LocallyIntegrableOn (remainder f a) (Ioi 0))
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖remainder f a t‖ ≤ C * t ^ N) :
    DifferentiableOn ℂ (mellin (remainder f a)) {s | -(N : ℝ) < s.re} := by
  intro s hs
  exact (mellin_differentiableAt_of_isBigO_rpow hlocal
    (remainder_isBigO_atTop f a (s.re + 1)) (lt_add_one _)
    (remainder_isBigO_atZero hbound) (show -(N : ℝ) < s.re from hs)).differentiableWithinAt

/-- The cleared numerator is holomorphic throughout the larger half-plane. -/
theorem differentiableOn_numerator
    (hlocal : LocallyIntegrableOn (remainder f a) (Ioi 0))
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖remainder f a t‖ ≤ C * t ^ N) :
    DifferentiableOn ℂ (numerator f a) {s | -(N : ℝ) < s.re} := by
  have hpoly (u : Finset (Fin N)) :
      Differentiable ℂ (fun s : ℂ => ∏ i ∈ u, (s + (Fin.val i : ℂ))) :=
    Differentiable.fun_finsetProd (u := u) fun i _ => differentiable_id.add_const (Fin.val i : ℂ)
  have hsum : Differentiable ℂ
      (fun s : ℂ => ∑ j : Fin N, (∏ i ∈ Finset.univ.erase j, (s + (Fin.val i : ℂ))) • a j) := by
    exact Differentiable.fun_sum (u := Finset.univ) fun j _ =>
      (hpoly (Finset.univ.erase j)).smul_const (a j)
  exact ((hpoly Finset.univ).differentiableOn.smul
    (differentiableOn_mellin_remainder hlocal hbound)).add hsum.differentiableOn

variable [CompleteSpace E]

private theorem hasMellin_monomial (j : ℕ) (c : E) {s : ℂ} (hs : 0 < s.re) :
    HasMellin ((Ioc 0 1).indicator fun t : ℝ => (t : ℂ) ^ j • c) s
      ((1 / (s + (j : ℂ))) • c) := by
  have h : 0 < s.re + (j : ℂ).re := by
    simpa only [Complex.natCast_re] using add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg j)
  obtain ⟨hi, hv⟩ := hasMellin_cpow_Ioc (j : ℂ) h
  simp only [Complex.cpow_natCast] at hi hv
  rw [Set.indicator_smul_const]
  constructor
  · simpa only [MellinConvergent, IntegrableOn, smul_eq_mul, ← mul_smul] using hi.smul_const c
  · simpa only [mellin, smul_eq_mul, ← mul_smul, integral_smul_const] using congrArg (· • c) hv

/-- The cleared numerator agrees with the denominator times the original integral for `re s > 0`. -/
theorem numerator_eq_smul_mellin
    (hlocal : LocallyIntegrableOn (remainder f a) (Ioi 0))
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖remainder f a t‖ ≤ C * t ^ N)
    {s : ℂ} (hs : 0 < s.re) :
    numerator f a s = denominator N s • mellin ((Ioc 0 1).indicator f) s := by
  let monomial (j : Fin N) : ℝ → E := (Ioc 0 1).indicator fun t => (t : ℂ) ^ j.val • a j
  have hm (j : Fin N) : HasMellin (monomial j) s ((1 / (s + (j.val : ℂ))) • a j) :=
    hasMellin_monomial j.val (a j) hs
  have hmi (j : Fin N) (_ : j ∈ Finset.univ) := (hm j).1
  have hsum : HasMellin (fun t => ∑ j, monomial j t) s
      (∑ j : Fin N, (1 / (s + (j.val : ℂ))) • a j) := by
    constructor
    · simpa only [MellinConvergent, IntegrableOn, Finset.smul_sum] using
        integrable_finsetSum Finset.univ hmi
    · simp only [mellin, Finset.smul_sum]
      rw [integral_finsetSum Finset.univ hmi]
      exact Finset.sum_congr rfl fun j _ => (hm j).2
  have hsplit : (fun t => remainder f a t + ∑ j, monomial j t) = (Ioc 0 1).indicator f := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [remainder, monomial, ht]
  have hrem := remainder_mellinConvergent hlocal hbound
    ((neg_nonpos.mpr (Nat.cast_nonneg N)).trans_lt hs)
  have hv := (hasMellin_add hrem hsum.1).2
  rw [hsplit, hsum.2] at hv
  rw [hv, numerator, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : s + (j.val : ℂ) ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
    exact (add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg j.val)).ne' hr
  rw [← mul_smul, denominator, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  rw [mul_assoc, one_div, mul_inv_cancel₀ hj, mul_one]

end Langlands.TruncatedMellin
