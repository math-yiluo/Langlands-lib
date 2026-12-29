import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Basic.Real.Basic

/-! # Volume comparison for two filtrations in a weighted basis -/

namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

variable {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem prod_bound (ord : AddValuation K (WithTop ℝ)) (x : ι → K) (u : ι → ℚ)
    (h : ∀ a, ((u a : ℝ) : WithTop ℝ) ≤ ord (x a)) (s : Finset ι) :
    (((∑ a ∈ s, u a : ℚ) : ℝ) : WithTop ℝ) ≤ ord (∏ a ∈ s, x a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Rat.cast_add, WithTop.coe_add,
      AddValuation.map_mul]
    exact add_le_add (h a) ih

/-- Each determinant term uses every source weight and every target weight once. -/
theorem det_bound (ord : AddValuation K (WithTop ℝ)) (B : Module.Basis ι K V)
    (f : V →ₗ[K] V) (u u' : ι → ℚ)
    (h : ∀ a b, (((u a - u' b : ℚ) : ℝ) : WithTop ℝ) ≤ ord (B.repr (f (B a)) b)) :
    (((∑ a, (u a - u' a) : ℚ) : ℝ) : WithTop ℝ) ≤ ord (LinearMap.det f) := by
  classical
  rw [← LinearMap.det_toMatrix B, Matrix.det_apply']
  refine AddValuation.map_le_sum _ fun σ _ => ?_
  have hsign : ord ((Equiv.Perm.sign σ : ℤ) : K) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e, AddValuation.map_neg]
  rw [AddValuation.map_mul, hsign, zero_add]
  have e : ∑ a, (u a - u' a) = ∑ a, (u a - u' (σ a)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ u']
  rw [e]
  refine prod_bound ord _ (fun a => u a - u' (σ a)) (fun a => ?_) Finset.univ
  rw [LinearMap.toMatrix_apply]
  exact h a (σ a)

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
