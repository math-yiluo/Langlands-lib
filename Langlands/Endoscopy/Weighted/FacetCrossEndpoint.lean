import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic

/-! # Comparing depths by the determinant -/

namespace Langlands.Endoscopy.Weighted.Facet.CrossEndpoint

/-- The total difference between the source and target depths. -/
def depthShift {J : Type*} [Fintype J] (r q : J → ℚ) : ℚ :=
  ∑ j, (r j - q j)

/-- Permuting the target basis leaves the total difference unchanged. -/
theorem depthShift_perm {J : Type*} [Fintype J] (r q : J → ℚ) (σ : Equiv.Perm J) :
    depthShift r (q ∘ σ) = depthShift r q := by
  simp only [depthShift, Function.comp_apply, Finset.sum_sub_distrib, Equiv.sum_comp σ q]

/-- A determinant estimate for an operator respecting two diagonal filtrations. -/
theorem det_bound {L : Type*} [Field L] {J : Type*} [Fintype J] [DecidableEq J]
    (v : AddValuation L (WithTop ℝ)) (A : Matrix J J L) (r q : J → ℚ)
    (h : ∀ i j, (((r j - q i : ℚ) : ℝ) : WithTop ℝ) ≤ v (A i j)) :
    (((∑ j, (r j - q j) : ℚ) : ℝ) : WithTop ℝ) ≤ v A.det := by
  classical
  rw [Matrix.det_apply]
  refine AddValuation.map_le_sum _ (fun σ _ => ?_)
  have hprod (s : Finset J) :
      (((∑ j ∈ s, (r j - q (σ j)) : ℚ) : ℝ) : WithTop ℝ) ≤ v (∏ j ∈ s, A (σ j) j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, AddValuation.map_mul, Rat.cast_add,
        WithTop.coe_add]
      exact add_le_add (h _ _) ih
  have he := hprod Finset.univ
  change (((depthShift r (q ∘ σ)) : ℝ) : WithTop ℝ) ≤ _ at he
  rw [depthShift_perm] at he
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs, depthShift] using he

/-- If the determinant is one, the sum of target depths is at least
the sum of source depths. -/
theorem sum_le_of_det_one {L : Type*} [Field L] {J : Type*} [Fintype J] [DecidableEq J]
    (v : AddValuation L (WithTop ℝ)) (A : Matrix J J L) (r q : J → ℚ)
    (h : ∀ i j, (((r j - q i : ℚ) : ℝ) : WithTop ℝ) ≤ v (A i j))
    (hd : A.det = 1) : ∑ j, r j ≤ ∑ j, q j := by
  have he := det_bound v A r q h
  rw [hd, AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe,
    Rat.cast_nonpos, Finset.sum_sub_distrib, sub_nonpos] at he
  exact he

end Langlands.Endoscopy.Weighted.Facet.CrossEndpoint
