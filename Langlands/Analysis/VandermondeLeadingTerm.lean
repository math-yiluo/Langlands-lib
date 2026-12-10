import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Vandermonde

/-! # Leading terms of products of Vandermonde determinants -/

noncomputable section

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Sum of the maximum weights over the two indices of each eigenvalue gap. -/
def vandermondeLeadingWeight (k : I → Fin n → ℤ) : ℤ :=
  ∑ v, ∑ i, ∑ j ∈ Ioi i, max (k v i) (k v j)

private def normalizedGap (a b : ℤ) (q : ℝ) (x y : ℂ) : ℂ :=
  (q : ℂ) ^ (max a b - b).toNat * y - (q : ℂ) ^ (max a b - a).toNat * x

private theorem exp_mul_normalizedGap (a b : ℤ) (t : ℝ) (x y : ℂ) :
    (Real.exp ((max a b : ℤ) * t) : ℂ) * normalizedGap a b (Real.exp (-t)) x y =
      (Real.exp (b * t) : ℂ) * y - (Real.exp (a * t) : ℂ) * x := by
  have h (c : ℤ) (hc : c ≤ max a b) :
      (Real.exp ((max a b : ℤ) * t) : ℂ) *
          (Real.exp (-t) : ℂ) ^ (max a b - c).toNat = (Real.exp (c * t) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    have hcast : ((max a b - c).toNat : ℝ) = ((max a b : ℤ) : ℝ) - (c : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hc), Int.cast_sub]
    rw [hcast]
    ring
  unfold normalizedGap
  rw [mul_sub, ← mul_assoc, ← mul_assoc, h b (le_max_right _ _), h a (le_max_left _ _)]

private theorem normalizedGap_zero_ne (a b : ℤ) (x y : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : a = b → x ≠ y) :
    normalizedGap a b 0 x y ≠ 0 := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hpos : (b - a).toNat ≠ 0 := by omega
    simpa [normalizedGap, max_eq_right hab.le, zero_pow hpos] using hy
  · subst b
    simpa [normalizedGap, sub_ne_zero] using (hne rfl).symm
  · have hpos : (a - b).toNat ≠ 0 := by omega
    simpa [normalizedGap, max_eq_left hab.le, zero_pow hpos] using hx

/-- The product of eigenvalue gaps has a continuous leading coefficient in
`q = exp (-t)`. The value at `q = 0` is nonzero at regular phase data. -/
def VandermondeLeadingTermStatement : Prop :=
  ∀ {V : Type*} [TopologicalSpace V] {I : Type*} [Fintype I] (n : ℕ)
    (k : I → Fin n → ℤ) (z : I → Fin n → V → ℂ) (x₀ : V),
    (∀ v i, Continuous (z v i)) →
    (∀ v i, z v i x₀ ≠ 0) →
    (∀ v i j, i ≠ j → k v i = k v j → z v i x₀ ≠ z v j x₀) →
    ∃ B : ℝ × V → ℂ, Continuous B ∧ B (0, x₀) ≠ 0 ∧
      ∀ (t : ℝ) (x : V),
        (∏ v, (Matrix.vandermonde (fun i => (Real.exp (k v i * t) : ℂ) * z v i x)).det) =
          (Real.exp (vandermondeLeadingWeight k * t) : ℂ) * B (Real.exp (-t), x)

theorem vandermondeLeadingTerm : VandermondeLeadingTermStatement := by
  intro V _ I _ n k z x₀ hz hn hd
  let B (p : ℝ × V) : ℂ :=
    ∏ v, ∏ i, ∏ j ∈ Ioi i, normalizedGap (k v i) (k v j) p.1 (z v i p.2) (z v j p.2)
  refine ⟨B, ?_, ?_, fun t x => ?_⟩
  · refine continuous_finsetProd _ fun v _ => continuous_finsetProd _ fun i _ =>
      continuous_finsetProd _ fun j _ => ?_
    unfold normalizedGap
    have hq := Complex.continuous_ofReal.comp (continuous_fst : Continuous (Prod.fst : ℝ × V → ℝ))
    exact ((hq.pow _).mul ((hz v j).comp continuous_snd)).sub
      ((hq.pow _).mul ((hz v i).comp continuous_snd))
  · refine prod_ne_zero_iff.mpr fun v _ => prod_ne_zero_iff.mpr fun i _ =>
      prod_ne_zero_iff.mpr fun j hj => ?_
    exact normalizedGap_zero_ne _ _ _ _ (hn v i) (hn v j) (hd v i j (mem_Ioi.mp hj).ne)
  · simp only [Matrix.det_vandermonde, vandermondeLeadingWeight, B, Int.cast_sum, sum_mul,
      Real.exp_sum, Complex.ofReal_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    exact (exp_mul_normalizedGap _ _ _ _ _).symm

/-- Exponential weights of a single rank-one split direction, with the
expanding and contracting lines in the first and last positions. -/
def rankOneVandermondeWeights (r : ℕ) (d : I) (v : I) (i : Fin (r + 2)) : ℤ := by
  classical
  exact if v = d then if i = 0 then 1 else if i = Fin.last (r + 1) then -1 else 0 else 0

theorem vandermondeLeadingWeight_rankOne (r : ℕ) (d : I) :
    vandermondeLeadingWeight (rankOneVandermondeWeights r d) = (r : ℤ) + 1 := by
  classical
  rw [vandermondeLeadingWeight, sum_eq_single d]
  · rw [sum_eq_single (0 : Fin (r + 2))]
    · have h (j : Fin (r + 2)) (hj : j ∈ Ioi (0 : Fin (r + 2))) :
          max (rankOneVandermondeWeights r d d 0) (rankOneVandermondeWeights r d d j) = 1 := by
        have hj₀ := (mem_Ioi.mp hj).ne'
        by_cases hjlast : j = Fin.last (r + 1) <;>
          norm_num [rankOneVandermondeWeights, hj₀, hjlast]
      rw [sum_congr rfl h]
      simp
    · intro i _ hi
      refine sum_eq_zero fun j hj => ?_
      have hij := mem_Ioi.mp hj
      have hj₀ := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
      have hilast := (lt_of_lt_of_le hij (Fin.le_last j)).ne
      by_cases hjlast : j = Fin.last (r + 1) <;>
        norm_num [rankOneVandermondeWeights, hi, hj₀, hilast, hjlast]
    · simp
  · intro v _ hv
    simp [rankOneVandermondeWeights, hv]
  · simp

end Langlands.Analysis
