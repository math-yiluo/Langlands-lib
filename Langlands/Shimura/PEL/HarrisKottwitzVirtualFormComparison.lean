import Langlands.Shimura.PEL.TraceSimilitudesBaseChange
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # Comparison of perfect alternating forms on the regular module -/

noncomputable section

open scoped TensorProduct
open LinearMap

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualForms

variable {R : Type*} [CommRing R]

/-- Over a field the map into the dual is an equivalence. After arbitrary
scalar extension it is still an equivalence, by base change of duals. -/
theorem perfect_baseChange {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Algebra F R] (H : LinearMap.BilinForm F V) (h : H.Nondegenerate) :
    (H.baseChange R).IsPerfPair := by
  let j := TensorProduct.mk F R V 1
  have hj : IsBaseChange R j := TensorProduct.isBaseChange _ _ _
  let e := (LinearEquiv.baseChange F R _ _ (H.toDual h)).trans hj.toDualBaseChange
  have he : (H.baseChange R) = e.toLinearMap := by
    apply hj.algHom_ext
    intro x
    apply hj.algHom_ext
    intro v
    change (H.baseChange R) (1 ⊗ₜ[F] x) (1 ⊗ₜ[F] v) = hj.toDualBaseChange (1 ⊗ₜ[F] H x) (j v)
    rw [hj.toDualBaseChange_tmul]
    simp [LinearMap.BilinForm.baseChange_tmul, Algebra.algebraMap_eq_smul_one]
  rw [he]
  exact LinearMap.IsPerfPair.of_bijective _ e.bijective

variable {A : Type*} [Ring A] [Algebra R A] (B H : LinearMap.BilinForm R A)
  [B.IsPerfPair] [H.IsPerfPair]

private def comparison : A ≃ₗ[R] A :=
  (LinearEquiv.ofBijective H (LinearMap.IsPerfPair.bijective_left H)).trans
    (LinearEquiv.ofBijective B (LinearMap.IsPerfPair.bijective_left B)).symm

private theorem comparison_spec (x y : A) : B (comparison B H x) y = H x y := by
  exact LinearMap.congr_fun ((LinearEquiv.ofBijective B (LinearMap.IsPerfPair.bijective_left B)).apply_symm_apply
    (H x)) y

variable (left : ∀ a : A, ∃ c : A,
  (∀ x y, B (a * x) y = B x (c * y)) ∧ ∀ x y, H (a * x) y = H x (c * y))

include left

private theorem comparison_mul (a x : A) : comparison B H (a * x) = a * comparison B H x := by
  obtain ⟨c, hc, hc'⟩ := left a
  apply (LinearMap.IsPerfPair.bijective_left B).1
  ext y
  rw [comparison_spec, hc, comparison_spec, hc']

/-- A common adjoint operation for left multiplication forces the comparison
map to be right multiplication by a unit. -/
def comparisonUnit (left : ∀ a : A, ∃ c : A,
    (∀ x y, B (a * x) y = B x (c * y)) ∧ ∀ x y, H (a * x) y = H x (c * y)) : Aˣ where
  val := comparison B H 1
  inv := (comparison B H).symm 1
  inv_val := by rw [← comparison_mul B H left, mul_one, LinearEquiv.apply_symm_apply]
  val_inv := by
    apply (comparison B H).injective
    rw [comparison_mul B H left, LinearEquiv.apply_symm_apply, mul_one]

theorem comparisonUnit_spec (x y : A) : B (x * (comparisonUnit B H left).val) y = H x y := by
  change B (x * comparison B H 1) y = _
  rw [← comparison_mul B H left, mul_one, comparison_spec]

theorem comparisonUnit_spec_right (hb : B.IsAlt) (hh : H.IsAlt) (x y : A) :
    B x (y * (comparisonUnit B H left).val) = H x y := by
  rw [← hb.neg_eq, comparisonUnit_spec, hh.neg_eq]

theorem comparisonUnit_commute (a c : A) (hb : ∀ x y, B (x * a) y = B x (y * c))
    (hh : ∀ x y, H (x * a) y = H x (y * c)) : Commute (comparisonUnit B H left).val a := by
  apply (LinearMap.IsPerfPair.bijective_left B).1
  ext y
  have h := comparisonUnit_spec B H left 1 (y * c)
  rw [one_mul, ← hh, one_mul] at h
  rw [hb, h, comparisonUnit_spec]

/-- If right multiplication by `c` is adjoint to the comparison unit for
`B`, then the two elements agree. -/
theorem comparisonUnit_selfadjoint (hb : B.IsAlt) (hh : H.IsAlt) (c : A)
    (hc : ∀ x y, B (x * (comparisonUnit B H left).val) y = B x (y * c)) :
    c = (comparisonUnit B H left).val := by
  apply (LinearMap.IsPerfPair.bijective_right B).1
  ext x
  have h := hc x 1
  rw [comparisonUnit_spec, one_mul] at h
  have h' := comparisonUnit_spec_right B H left hb hh x 1
  rw [one_mul] at h'
  exact h.symm.trans h'.symm

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualForms
