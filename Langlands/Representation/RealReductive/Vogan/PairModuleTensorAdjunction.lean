import Langlands.Representation.RealReductive.Vogan.PairModuleFiniteTensor
import Langlands.Representation.RealReductive.CompactCartanTensorOccurrence

/-! # Evaluation adjunction for finite tensor factors of pair modules -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair.ModuleRep

open Langlands.Algebra (dualLieRepresentation)
open Langlands.RealReductive
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

variable (X Y : ModuleRep.{u, v, w} P) (F : ModuleRep.{u, v, w'} P) [FiniteDimensional ℂ F.Space]

/-- Evaluate the finite-dimensional tensor factor against the dual input. -/
def tensorAdjunction : (X.Space →ₗ[ℂ] Y.Space ⊗[ℂ] F.Space) ≃
    (X.Space ⊗[ℂ] Module.Dual ℂ F.Space →ₗ[ℂ] Y.Space) where
  toFun f := TensorProduct.lift ((tensorDualEvaluationEquiv Y.Space F.Space).toLinearMap.comp f)
  invFun a := (tensorDualEvaluationEquiv Y.Space F.Space).symm.toLinearMap.comp (TensorProduct.curry a)
  left_inv f := by
    apply LinearMap.ext
    intro x
    apply (tensorDualEvaluationEquiv Y.Space F.Space).injective
    ext ℓ
    simp
  right_inv a := by
    apply TensorProduct.ext'
    intro x ℓ
    simp

@[simp] theorem tensorAdjunction_tmul (f : X.Space →ₗ[ℂ] Y.Space ⊗[ℂ] F.Space)
    (x : X.Space) (ℓ : Module.Dual ℂ F.Space) :
    tensorAdjunction X Y F f (x ⊗ₜ[ℂ] ℓ) =
      tensorDualEvaluationEquiv Y.Space F.Space (f x) ℓ := by
  change TensorProduct.lift ((tensorDualEvaluationEquiv Y.Space F.Space).toLinearMap.comp f)
    (x ⊗ₜ[ℂ] ℓ) = _
  rw [TensorProduct.lift.tmul]
  rfl

private theorem tensorEvaluation_group (k : K) (z : Y.Space ⊗[ℂ] F.Space)
    (ℓ : Module.Dual ℂ F.Space) :
    tensorDualEvaluationEquiv Y.Space F.Space (tensorKRepresentation Y.groupAction F.groupAction k z) ℓ =
      Y.groupAction k (tensorDualEvaluationEquiv Y.Space F.Space z (F.groupAction.dual k⁻¹ ℓ)) := by
  induction z using TensorProduct.inductionOn with
  | tmul y f =>
    simp only [tensorKRepresentation_tmul, tensorDualEvaluationEquiv_tmul, map_smul]
    change _ = ℓ (F.groupAction (k⁻¹)⁻¹ f) • Y.groupAction k y
    rw [inv_inv]
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]

private theorem tensorEvaluation_lie (a : L) (z : Y.Space ⊗[ℂ] F.Space)
    (ℓ : Module.Dual ℂ F.Space) :
    tensorDualEvaluationEquiv Y.Space F.Space (tensorLieAction Y.lieAction F.lieAction a z) ℓ =
      Y.lieAction a (tensorDualEvaluationEquiv Y.Space F.Space z ℓ) -
        tensorDualEvaluationEquiv Y.Space F.Space z (dualLieRepresentation F.lieAction a ℓ) := by
  induction z using TensorProduct.inductionOn with
  | tmul y f => simp [sub_eq_add_neg]
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
    abel

/-- Evaluation preserves both compact and Lie intertwining in the tensor
adjunction between a finite module and its dual. -/
def PairModuleTensorAdjunctionStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (L : Type v) [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)
    (X Y : ModuleRep.{u, v, w} P) (F : ModuleRep.{u, v, w'} P) [FiniteDimensional ℂ F.Space]
    (hOne : ∀ γ a, P.IsTangent γ a → γ 0 = 1)
    (hInv : ∀ γ a, P.IsTangent γ a → P.IsTangent (fun t => (γ t)⁻¹) (-a))
    (f : X.Space →ₗ[ℂ] Y.Space ⊗[ℂ] F.Space),
    X.Intertwines (Y.tensorProduct F hOne) f ↔
      (X.tensorProduct (F.finiteDual hInv) hOne).Intertwines Y (tensorAdjunction X Y F f)

theorem pairModuleTensorAdjunction : PairModuleTensorAdjunctionStatement.{u, v, w, w'} := by
  intro K _ _ _ L _ _ P X Y F _ hOne hInv f
  let D := F.finiteDual hInv
  let ev := tensorDualEvaluationEquiv Y.Space F.Space
  let a := tensorAdjunction X Y F f
  have ha (x : X.Space) (ℓ : D.Space) : a (x ⊗ₜ[ℂ] ℓ) = ev (f x) ℓ :=
    tensorAdjunction_tmul X Y F f x ℓ
  have hDK (k : K) (ℓ : D.Space) : D.groupAction k⁻¹ (D.groupAction k ℓ) = ℓ :=
    D.groupAction.inv_self_apply k ℓ
  constructor
  · intro hf
    constructor
    · intro k z
      induction z using TensorProduct.inductionOn with
      | tmul x ℓ =>
        change a (tensorKRepresentation X.groupAction D.groupAction k (x ⊗ₜ[ℂ] ℓ)) =
          Y.groupAction k (a (x ⊗ₜ[ℂ] ℓ))
        have hK : f (X.groupAction k x) = tensorKRepresentation Y.groupAction F.groupAction k (f x) :=
          hf.1 k x
        rw [tensorKRepresentation_tmul, ha, ha, hK, tensorEvaluation_group Y F]
        change Y.groupAction k (ev (f x) (D.groupAction k⁻¹ (D.groupAction k ℓ))) = _
        rw [hDK]
      | add x y hx hy => simp only [map_add, hx, hy]
    · intro b z
      induction z using TensorProduct.inductionOn with
      | tmul x ℓ =>
        change a (tensorLieAction X.lieAction D.lieAction b (x ⊗ₜ[ℂ] ℓ)) =
          Y.lieAction b (a (x ⊗ₜ[ℂ] ℓ))
        have hL : f (X.lieAction b x) = tensorLieAction Y.lieAction F.lieAction b (f x) := hf.2 b x
        rw [tensorLieAction_tmul, map_add, ha, ha, ha, hL, tensorEvaluation_lie Y F]
        change _ - ev (f x) (D.lieAction b ℓ) + ev (f x) (D.lieAction b ℓ) = _
        abel
      | add x y hx hy => simp only [map_add, hx, hy]
  · intro hf
    constructor
    · intro k x
      change f (X.groupAction k x) = tensorKRepresentation Y.groupAction F.groupAction k (f x)
      apply ev.injective
      apply LinearMap.ext
      intro ℓ
      have h := hf.1 k (x ⊗ₜ[ℂ] (D.groupAction k⁻¹ ℓ))
      change a (tensorKRepresentation X.groupAction D.groupAction k (x ⊗ₜ[ℂ] (D.groupAction k⁻¹ ℓ))) =
        Y.groupAction k (a (x ⊗ₜ[ℂ] (D.groupAction k⁻¹ ℓ))) at h
      rw [tensorKRepresentation_tmul, ha, ha, D.groupAction.self_inv_apply] at h
      rw [tensorEvaluation_group Y F]
      exact h
    · intro b x
      change f (X.lieAction b x) = tensorLieAction Y.lieAction F.lieAction b (f x)
      apply ev.injective
      apply LinearMap.ext
      intro ℓ
      have h := hf.2 b (x ⊗ₜ[ℂ] ℓ)
      change a (tensorLieAction X.lieAction D.lieAction b (x ⊗ₜ[ℂ] ℓ)) =
        Y.lieAction b (a (x ⊗ₜ[ℂ] ℓ)) at h
      rw [tensorLieAction_tmul, map_add, ha, ha, ha] at h
      rw [tensorEvaluation_lie Y F]
      exact eq_sub_iff_add_eq.mpr h

#check PairModuleTensorAdjunctionStatement

end Langlands.Archimedean.HarishChandraPair.ModuleRep
