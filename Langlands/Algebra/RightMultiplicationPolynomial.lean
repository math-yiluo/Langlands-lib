import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Rational polynomial relations in a right multiplication frame -/

noncomputable section

open scoped TensorProduct
open Polynomial

namespace Langlands.Algebra

variable (R B : Type*) [CommRing R] [Ring B] [Algebra R B]

/-- The opposite algebra acts on the regular module by right multiplication. -/
def rightMultiplication : Bᵐᵒᵖ →ₐ[R] Module.End R B :=
  (AlgHom.mulLeftRight R B).comp Algebra.TensorProduct.includeRight

@[simp] theorem rightMultiplication_apply (b : Bᵐᵒᵖ) (x : B) :
    rightMultiplication R B b x = x * b.unop := by
  change AlgHom.mulLeftRight R B ((1 : B) ⊗ₜ[R] b) x = _
  rw [AlgHom.mulLeftRight_apply, one_mul]

theorem rightMultiplication_injective : Function.Injective (rightMultiplication R B) := by
  intro b c h
  apply MulOpposite.unop_injective
  simpa only [rightMultiplication_apply, one_mul] using
    DFunLike.congr_fun h (1 : B)

variable {R B}
variable {S M : Type*} [CommRing S] [Algebra R S] [AddCommGroup M]
  [Module S M] [Module R M] [IsScalarTower R S M] [SMulCommClass S R M]

/-- A polynomial over the scalars of a right multiplication frame annihilates
a power of the framed element if it annihilates that power of the operator. -/
theorem aeval_eq_zero_of_rightMultiplication_frame
    (e : B ≃ₗ[R] M) (b : B) (T : Module.End S M)
    (h : ∀ x : B, T (e x) = e (x * b)) (n : ℕ) {P : R[X]}
    (hP : aeval (T ^ n) P = 0) : aeval (b ^ n) P = 0 := by
  let res : Module.End S M →ₐ[R] Module.End R M :=
    { toFun := LinearMap.restrictScalars R
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  let right := (e.conjAlgEquiv R).toAlgHom.comp (rightMultiplication R B)
  have hr : right (MulOpposite.op b) = res T := by
    ext x
    change e (rightMultiplication R B (MulOpposite.op b) (e.symm x)) = T x
    rw [rightMultiplication_apply]
    simpa only [MulOpposite.unop_op, e.apply_symm_apply] using (h (e.symm x)).symm
  have hrn : right (MulOpposite.op (b ^ n)) = res (T ^ n) := by
    rw [MulOpposite.op_pow, map_pow, hr, map_pow]
  have hinj : Function.Injective right :=
    (e.conjAlgEquiv R).injective.comp (rightMultiplication_injective R B)
  apply MulOpposite.op_injective
  apply hinj
  rw [← aeval_op_apply, ← aeval_algHom_apply, hrn, aeval_algHom_apply, hP, map_zero]
  exact (map_zero right).symm

end Langlands.Algebra
