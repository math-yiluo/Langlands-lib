import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Order.Interval.Finset.Basic

/-!
# Integrality of the partial sums of a polynomial relation

Let `x` be an element of a domain `A` over a ring `R` satisfying a polynomial relation
`a₀ + a₁ x + ⋯ + a_d x ^ d = 0` with coefficients in `R`. Then the partial sums
`s_j = a_j + a_{j+1} x + ⋯ + a_d x ^ (d - j)` are integral over `R`
(`isIntegral_sum_Icc_smul_pow`): multiplication by `s_j` preserves the `R`-module spanned by
`1, x, …, x ^ d`, because `s_j x ^ j = -(a₀ + ⋯ + a_{j-1} x ^ (j - 1))`.

As a consequence, an element of valuation at most `1` in an algebraic extension of a valued field
is a quotient of two elements integral over the valuation ring whose denominator has valuation
`1` (`exists_isIntegral_mul_eq_of_valuation_le_one`). This is the classical argument showing that
the localizations of the integral closure of a valuation ring at its maximal ideals are valuation
rings.
-/

open Finset

namespace Langlands.CommutativeAlgebra

section PartialSums

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]

omit [IsDomain A] in
/-- The partial sum `s_j = ∑_{j ≤ i ≤ d} a_i x ^ (i - j)` of a relation
`∑_{i ≤ d} a_i x ^ i = 0`, multiplied by `x ^ j`, is `- ∑_{i < j} a_i x ^ i`. -/
theorem sum_Icc_smul_pow_mul_pow (x : A) (a : ℕ → R) (d : ℕ)
    (hx : ∑ i ∈ range (d + 1), a i • x ^ i = 0) {j : ℕ} (hj : j ≤ d + 1) :
    (∑ i ∈ Icc j d, a i • x ^ (i - j)) * x ^ j = -∑ i ∈ range j, a i • x ^ i := by
  have h1 : (∑ i ∈ Icc j d, a i • x ^ (i - j)) * x ^ j = ∑ i ∈ Icc j d, a i • x ^ i := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_Icc.mp hi).1]
  have h2 : ∑ i ∈ range (d + 1), a i • x ^ i =
      ∑ i ∈ range j, a i • x ^ i + ∑ i ∈ Icc j d, a i • x ^ i := by
    rw [← sum_range_add_sum_Ico _ hj]
    congr 1
  rw [h1, eq_neg_iff_add_eq_zero, add_comm, ← h2, hx]

/-- **Integrality of partial sums.** If `∑_{i ≤ d} a_i x ^ i = 0` in a domain `A` over `R`, with
coefficients `a_i` in `R`, then every partial sum `∑_{j ≤ i ≤ d} a_i x ^ (i - j)` is integral over
`R`. -/
theorem isIntegral_sum_Icc_smul_pow (x : A) (a : ℕ → R) (d : ℕ)
    (hx : ∑ i ∈ range (d + 1), a i • x ^ i = 0) (j : ℕ) :
    IsIntegral R (∑ i ∈ Icc j d, a i • x ^ (i - j)) := by
  classical
  let N : Submodule R A := Submodule.span R ((fun i : ℕ => x ^ i) '' (range (d + 1) : Set ℕ))
  have hmem : ∀ i, i ≤ d → x ^ i ∈ N := fun i hi =>
    Submodule.subset_span ⟨i, mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le hi)), rfl⟩
  have hN : N ≠ ⊥ := by
    intro h
    have h1 : (1 : A) ∈ N := by simpa using hmem 0 (Nat.zero_le d)
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hfg : N.FG := Submodule.fg_span ((range (d + 1)).finite_toSet.image _)
  refine isIntegral_of_smul_mem_submodule N hN hfg _ fun m hm => ?_
  refine Submodule.span_induction (p := fun m _ =>
    (∑ i ∈ Icc j d, a i • x ^ (i - j)) • m ∈ N) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨i, hi, rfl⟩
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hi))
    rw [smul_eq_mul]
    beta_reduce
    by_cases hij : i < j
    · rw [sum_mul]
      refine Submodule.sum_mem _ fun l hl => ?_
      rw [smul_mul_assoc, ← pow_add]
      refine Submodule.smul_mem _ _ (hmem _ ?_)
      have := mem_Icc.mp hl
      omega
    · have hji : j ≤ i := not_lt.mp hij
      have hsplit : x ^ i = x ^ j * x ^ (i - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hji]
      rw [hsplit, ← mul_assoc, sum_Icc_smul_pow_mul_pow x a d hx (by omega), neg_mul, sum_mul]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl => ?_)
      rw [smul_mul_assoc, ← pow_add]
      refine Submodule.smul_mem _ _ (hmem _ ?_)
      have := mem_range.mp hl
      omega
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro m₁ m₂ _ _ h₁ h₂
    rw [smul_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro r m _ h
    rw [smul_comm]
    exact Submodule.smul_mem _ _ h

end PartialSums

section Valuation

variable {F Ω Γ₀ : Type*} [Field F] [Field Ω] [Algebra F Ω]
  [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Ω Γ₀)

/-- **Fractions with unit denominators.** Let `v` be a valuation on a field `Ω` and `F` a
subfield over which `x : Ω` is algebraic, and let `R` be a subring of `Ω` containing the elements
of `F` of valuation at most `1`. If `v x ≤ 1`, there are `s` and `b` in `Ω`, integral over `R`,
with `v s = 1` and `x * s = b`. -/
theorem exists_isIntegral_mul_eq_of_valuation_le_one (R : Subring Ω)
    (hR : ∀ a : F, v (algebraMap F Ω a) ≤ 1 → algebraMap F Ω a ∈ R) {x : Ω}
    (hx : IsAlgebraic F x) (hv : v x ≤ 1) :
    ∃ s b : Ω, IsIntegral R s ∧ IsIntegral R b ∧ v s = 1 ∧ x * s = b := by
  classical
  obtain ⟨f, hf0, hfx⟩ := hx
  -- the coefficient of largest valuation, of largest index among those
  have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf0
  obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image f.support
    (fun i => v (algebraMap F Ω (f.coeff i))) hne
  let S := f.support.filter fun i =>
    v (algebraMap F Ω (f.coeff i)) = v (algebraMap F Ω (f.coeff i₀))
  have hS : S.Nonempty := ⟨i₀, mem_filter.mpr ⟨hi₀, rfl⟩⟩
  obtain ⟨j, hjS, hjmax⟩ : ∃ j, j ∈ S ∧ ∀ i ∈ S, i ≤ j :=
    ⟨S.max' hS, S.max'_mem hS, fun i hi => S.le_max' i hi⟩
  have hjsupp : j ∈ f.support := (mem_filter.mp hjS).1
  have hjval : v (algebraMap F Ω (f.coeff j)) = v (algebraMap F Ω (f.coeff i₀)) :=
    (mem_filter.mp hjS).2
  have hcj : f.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hjsupp
  let c : F := (f.coeff j)⁻¹
  let d := f.natDegree
  -- scaled coefficients, in `R`
  have hle : ∀ i, v (algebraMap F Ω (c * f.coeff i)) ≤ 1 := by
    intro i
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    have hjne : v (algebraMap F Ω (f.coeff j)) ≠ 0 := by
      rw [ne_eq, map_eq_zero, map_eq_zero_iff _ (algebraMap F Ω).injective]
      exact hcj
    rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hjne), mul_one, hjval]
    by_cases hi : i ∈ f.support
    · exact hmax i hi
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero, map_zero]
      exact zero_le
  have hlt : ∀ i, j < i → v (algebraMap F Ω (c * f.coeff i)) < 1 := by
    intro i hji
    refine lt_of_le_of_ne (hle i) fun h1 => ?_
    have hjne : v (algebraMap F Ω (f.coeff j)) ≠ 0 := by
      rw [ne_eq, map_eq_zero, map_eq_zero_iff _ (algebraMap F Ω).injective]
      exact hcj
    rw [map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ hjne] at h1
    have hisupp : i ∈ f.support := by
      rw [Polynomial.mem_support_iff]
      rintro h0
      rw [h0, map_zero, map_zero] at h1
      exact hjne h1
    have hiS : i ∈ S := mem_filter.mpr ⟨hisupp, h1.symm.trans hjval⟩
    exact absurd (hjmax i hiS) (not_le.mpr hji)
  let a : ℕ → R := fun i => ⟨algebraMap F Ω (c * f.coeff i), hR _ (hle i)⟩
  have hjd : j ≤ d := Polynomial.le_natDegree_of_mem_supp j hjsupp
  have hrel : ∑ i ∈ range (d + 1), a i • x ^ i = 0 := by
    have h1 : ∑ i ∈ range (d + 1), a i • x ^ i =
        algebraMap F Ω c * ∑ i ∈ range (d + 1), f.coeff i • x ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change algebraMap F Ω (c * f.coeff i) * x ^ i = _
      rw [map_mul, mul_assoc, Algebra.smul_def]
    rw [h1, ← Polynomial.aeval_eq_sum_range, hfx, mul_zero]
  have hunit : c * f.coeff j = 1 := inv_mul_cancel₀ hcj
  -- the partial sum at `j` has valuation one
  have hsplit : ∑ i ∈ Icc j d, a i • x ^ (i - j) =
      1 + ∑ i ∈ Ioc j d, a i • x ^ (i - j) := by
    rw [← sum_Ioc_add_eq_sum_Icc hjd, add_comm, Nat.sub_self, pow_zero]
    congr 1
    change algebraMap F Ω (c * f.coeff j) * 1 = 1
    rw [hunit, map_one, mul_one]
  have hrest : v (∑ i ∈ Ioc j d, a i • x ^ (i - j)) < 1 := by
    refine Valuation.map_sum_lt v one_ne_zero fun i hi => ?_
    change v (algebraMap F Ω (c * f.coeff i) * x ^ (i - j)) < 1
    rw [map_mul, map_pow]
    exact mul_lt_one_of_lt_of_le (hlt i (mem_Ioc.mp hi).1) (pow_le_one₀ zero_le hv)
  have hvs : v (∑ i ∈ Icc j d, a i • x ^ (i - j)) = 1 := by
    rw [hsplit]
    exact v.map_one_add_of_lt hrest
  have hj0 : j ≠ 0 := by
    rintro h0
    have hzero : ∑ i ∈ Icc j d, a i • x ^ (i - j) = 0 := by
      rw [← hrel, h0]
      refine sum_congr ?_ fun i _ => by rw [Nat.sub_zero]
      ext i
      simp only [mem_Icc, mem_range]
      omega
    rw [hzero, map_zero] at hvs
    exact zero_ne_one hvs
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine ⟨∑ i ∈ Icc (j' + 1) d, a i • x ^ (i - (j' + 1)), _,
    isIntegral_sum_Icc_smul_pow x a d hrel (j' + 1), ?_, hvs, rfl⟩
  have hmul : x * ∑ i ∈ Icc (j' + 1) d, a i • x ^ (i - (j' + 1)) =
      ∑ i ∈ Icc j' d, a i • x ^ (i - j') - algebraMap R Ω (a j') := by
    have hIcc : Icc (j' + 1) d = Ioc j' d := by
      ext i
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [← sum_Ioc_add_eq_sum_Icc (Nat.le_of_succ_le hjd), Nat.sub_self, pow_zero,
      Algebra.smul_def, mul_one, add_sub_cancel_right, mul_sum, ← hIcc]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_Icc.mp hi).1
    rw [mul_smul_comm, ← pow_succ']
    congr 2
    omega
  rw [hmul]
  exact (isIntegral_sum_Icc_smul_pow x a d hrel j').sub isIntegral_algebraMap

end Valuation

end Langlands.CommutativeAlgebra
