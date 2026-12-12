import Langlands.Representation.RealReductive.Vogan.CoinductionKernels
import Langlands.Representation.RealReductive.HarishChandraTensoring
import Langlands.Algebra.FiniteDimensionalLieHighestWeight

/-! # Tensor and finite dual pair modules -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair.ModuleRep

open Langlands.Algebra (dualLieRepresentation)
open Langlands.RealReductive
open Langlands.Representation (HasContinuousFiniteOrbits)
open scoped TensorProduct
open private hasDerivAt_tensorKRepresentation_tmul from
  Langlands.Representation.RealReductive.HarishChandraTensoring

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

/-- Tensor the group actions diagonally and the Lie actions by the Leibniz rule.
Only the condition that tangent curves start at the identity is needed here. -/
abbrev tensorProduct (X : ModuleRep.{u, v, w} P) (F : ModuleRep.{u, v, w'} P)
    (hOne : ∀ γ a, P.IsTangent γ a → γ 0 = 1) : ModuleRep.{u, v, max w w'} P where
  Space := X.Space ⊗[ℂ] F.Space
  groupAction := tensorKRepresentation X.groupAction F.groupAction
  lieAction := tensorLieAction X.lieAction F.lieAction
  isGKModule := by
    have hCont := HasContinuousFiniteOrbits.tprod (ρ := X.groupAction) (σ := F.groupAction)
      ⟨X.isGKModule.1, X.isGKModule.2.1⟩ ⟨F.isGKModule.1, F.isGKModule.2.1⟩
    refine ⟨hCont.1, hCont.2, ?_, ?_⟩
    · intro γ a h z ℓ
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        exact hasDerivAt_tensorKRepresentation_tmul X.isGKModule F.isGKModule h (hOne γ a h) x y ℓ
      | add x y hx hy => simpa only [map_add] using hx.fun_add hy
    · intro k a z
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [tensorKRepresentation_tmul, tensorLieAction_tmul, map_add,
          X.isGKModule.2.2.2, F.isGKModule.2.2.2]
      | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorProduct_intertwines {X Y : ModuleRep.{u, v, w} P} {F : ModuleRep.{u, v, w'} P}
    {hOne : ∀ γ a, P.IsTangent γ a → γ 0 = 1} {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) :
    (X.tensorProduct F hOne).Intertwines (Y.tensorProduct F hOne) (f.rTensor F.Space) := by
  constructor
  · intro k z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change f.rTensor F.Space (tensorKRepresentation X.groupAction F.groupAction k (x ⊗ₜ[ℂ] y)) =
        tensorKRepresentation Y.groupAction F.groupAction k (f.rTensor F.Space (x ⊗ₜ[ℂ] y))
      rw [tensorKRepresentation_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        tensorKRepresentation_tmul, hf.1]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro a z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change f.rTensor F.Space (tensorLieAction X.lieAction F.lieAction a (x ⊗ₜ[ℂ] y)) =
        tensorLieAction Y.lieAction F.lieAction a (f.rTensor F.Space (x ⊗ₜ[ℂ] y))
      simp only [tensorLieAction_tmul, map_add, LinearMap.rTensor_tmul]
      rw [hf.2]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

private theorem eval_finiteDual (F : ModuleRep.{u, v, w} P) [FiniteDimensional ℂ F.Space]
    (ℓ : Module.Dual ℂ (Module.Dual ℂ F.Space)) :
    ∃ x : F.Space, ∀ f : Module.Dual ℂ F.Space, ℓ f = f x := by
  let e := Module.evalEquiv ℂ F.Space
  refine ⟨e.symm ℓ, fun f => ?_⟩
  exact (LinearMap.congr_fun (e.apply_symm_apply ℓ) f).symm

/-- The finite-dimensional contragredient is a pair module:
the group acts by inverse transpose and the Lie algebra by negative transpose. -/
abbrev finiteDual [IsTopologicalGroup K] (F : ModuleRep.{u, v, w} P) [FiniteDimensional ℂ F.Space]
    (hInv : ∀ γ a, P.IsTangent γ a → P.IsTangent (fun t => (γ t)⁻¹) (-a)) :
    ModuleRep.{u, v, w} P where
  Space := Module.Dual ℂ F.Space
  groupAction := F.groupAction.dual
  lieAction := dualLieRepresentation F.lieAction
  isGKModule := by
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · change Module.Finite ℂ (FiniteVectors.orbitSpan F.groupAction.dual x)
      infer_instance
    · intro f ℓ
      obtain ⟨x, hEval⟩ := eval_finiteDual F ℓ
      simp_rw [hEval]
      exact (F.isGKModule.2.1 x f).comp continuous_inv
    · intro γ a hγ f ℓ
      obtain ⟨x, hEval⟩ := eval_finiteDual F ℓ
      simp_rw [hEval]
      change HasDerivAt (fun t => f (F.groupAction (γ t)⁻¹ x)) (-f (F.lieAction a x)) 0
      have h := F.isGKModule.2.2.1 _ _ (hInv γ a hγ) x f
      simpa only [map_neg, LinearMap.neg_apply] using h
    · intro k a f
      apply LinearMap.ext
      intro x
      change -f (F.lieAction a (F.groupAction k⁻¹ x)) =
        -f (F.groupAction k⁻¹ (F.lieAction (P.ad k a) x))
      have h := F.isGKModule.2.2.2 k⁻¹ (P.ad k a) x
      have hFix : P.ad k⁻¹ (P.ad k a) = a := by
        change (P.ad k⁻¹ * P.ad k) a = a
        rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [hFix] at h
      rw [h]

/-- The pair-module structures on a tensor and a finite dual use the
diagonal tensor action and the contragredient action, respectively. -/
def PairModuleFiniteDualStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (L : Type v) [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)
    (F : ModuleRep.{u, v, w} P) [FiniteDimensional ℂ F.Space],
    (∀ γ a, P.IsTangent γ a → P.IsTangent (fun t => (γ t)⁻¹) (-a)) →
      P.IsGKModule F.groupAction.dual (dualLieRepresentation F.lieAction)

theorem pairModuleFiniteDual : PairModuleFiniteDualStatement.{u, v, w} := by
  intro K _ _ _ L _ _ P F _ hInv
  exact (F.finiteDual hInv).isGKModule

#check PairModuleFiniteDualStatement

end Langlands.Archimedean.HarishChandraPair.ModuleRep
