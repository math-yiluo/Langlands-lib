import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Representation.RealReductive.TensoringFunctor
import Mathlib.LinearAlgebra.Contraction

/-! # Adjunction with a finite-dimensional tensor factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V F W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ F]

local notation "Fᵛ" => Module.Dual ℂ F

private def dualTensorEvaluation : W ⊗[ℂ] Fᵛ ≃ₗ[ℂ] (F →ₗ[ℂ] W) :=
  (TensorProduct.comm ℂ W Fᵛ).trans (dualTensorHomEquiv ℂ F W)

@[simp] private theorem dualTensorEvaluation_tmul (w : W) (ℓ : Fᵛ) (f : F) :
    dualTensorEvaluation (w ⊗ₜ[ℂ] ℓ) f = ℓ f • w :=
  rfl

/-- The linear adjunction for a finite-dimensional right tensor factor. -/
def tensorRightDualAdjunction :
    (V ⊗[ℂ] F →ₗ[ℂ] W) ≃ₗ[ℂ] (V →ₗ[ℂ] W ⊗[ℂ] Fᵛ) :=
  (TensorProduct.lift.equiv (RingHom.id ℂ) V F W).symm.trans
    (LinearEquiv.congrRight dualTensorEvaluation.symm)

private theorem tensorRightDualAdjunction_eval (q : V ⊗[ℂ] F →ₗ[ℂ] W) (v : V) (f : F) :
    dualTensorEvaluation (tensorRightDualAdjunction q v) f = q (v ⊗ₜ[ℂ] f) := by
  change dualTensorEvaluation (dualTensorEvaluation.symm (TensorProduct.curry q v)) f = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.curry_apply]

section Group

variable {K : Type*} [Group K]
  (ρV : Representation ℂ K V) (ρF : Representation ℂ K F) (ρW : Representation ℂ K W)

private theorem dualTensorEvaluation_compact (k : K) (z : W ⊗[ℂ] Fᵛ) (f : F) :
    dualTensorEvaluation (tensorKRepresentation ρW ρF.dual k z) f =
      ρW k (dualTensorEvaluation z (ρF k⁻¹ f)) := by
  induction z using TensorProduct.inductionOn with
  | tmul w ℓ =>
    simp only [tensorKRepresentation_tmul, dualTensorEvaluation_tmul, Representation.dual_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, map_smul]
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- The adjunction carries compact intertwiners to compact intertwiners in both directions. -/
theorem tensorRightDualAdjunction_intertwines_compact_iff (q : V ⊗[ℂ] F →ₗ[ℂ] W) :
    (∀ k z, q (tensorKRepresentation ρV ρF k z) = ρW k (q z)) ↔
      ∀ k v, tensorRightDualAdjunction q (ρV k v) =
        tensorKRepresentation ρW ρF.dual k (tensorRightDualAdjunction q v) := by
  have hinv (k : K) (f : F) : ρF k (ρF k⁻¹ f) = f := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  constructor
  · intro h k v
    apply dualTensorEvaluation.injective
    apply LinearMap.ext
    intro f
    rw [dualTensorEvaluation_compact, tensorRightDualAdjunction_eval, tensorRightDualAdjunction_eval,
      ← h, tensorKRepresentation_tmul, hinv]
  · intro h k z
    induction z using TensorProduct.inductionOn with
    | tmul v f =>
      have he := congrArg (fun t => dualTensorEvaluation t (ρF k f)) (h k v)
      have hf : ρF k⁻¹ (ρF k f) = f := by simpa only [inv_inv] using hinv k⁻¹ f
      simpa only [dualTensorEvaluation_compact, tensorRightDualAdjunction_eval,
        tensorKRepresentation_tmul, hf] using he
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]

end Group

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
  (dW : L →ₗ⁅ℂ⁆ Module.End ℂ W)

private theorem dualTensorEvaluation_lie (Y : L) (z : W ⊗[ℂ] Fᵛ) (f : F) :
    dualTensorEvaluation (tensorLieAction dW (dualLieRepresentation dF) Y z) f =
      dW Y (dualTensorEvaluation z f) - dualTensorEvaluation z (dF Y f) := by
  induction z using TensorProduct.inductionOn with
  | tmul w ℓ =>
    simp [sub_eq_add_neg]
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
    abel

/-- The adjunction carries Lie intertwiners to Lie intertwiners in both directions. -/
theorem tensorRightDualAdjunction_intertwines_lie_iff (q : V ⊗[ℂ] F →ₗ[ℂ] W) :
    (∀ Y z, q (tensorLieAction dV dF Y z) = dW Y (q z)) ↔
      ∀ Y v, tensorRightDualAdjunction q (dV Y v) =
        tensorLieAction dW (dualLieRepresentation dF) Y (tensorRightDualAdjunction q v) := by
  constructor
  · intro h Y v
    apply dualTensorEvaluation.injective
    apply LinearMap.ext
    intro f
    rw [dualTensorEvaluation_lie, tensorRightDualAdjunction_eval, tensorRightDualAdjunction_eval,
      tensorRightDualAdjunction_eval, eq_sub_iff_add_eq]
    simpa only [tensorLieAction_tmul, map_add] using h Y (v ⊗ₜ[ℂ] f)
  · intro h Y z
    induction z using TensorProduct.inductionOn with
    | tmul v f =>
      have he := congrArg (fun t => dualTensorEvaluation t f) (h Y v)
      change dualTensorEvaluation (tensorRightDualAdjunction q (dV Y v)) f = _ at he
      rw [dualTensorEvaluation_lie, tensorRightDualAdjunction_eval, tensorRightDualAdjunction_eval,
        tensorRightDualAdjunction_eval, eq_sub_iff_add_eq] at he
      simpa only [tensorLieAction_tmul, map_add] using he
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]

end Lie

end Langlands.RealReductive
