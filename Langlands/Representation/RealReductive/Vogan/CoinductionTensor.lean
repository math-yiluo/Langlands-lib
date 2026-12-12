import Langlands.Representation.RealReductive.Vogan.PairModuleTensorAdjunction

/-! # Tensoring a coinduced Harish-Chandra pair module -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

open Langlands.RealReductive
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v u' v' w

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

private theorem tensorEvaluation_rTensor {V W F : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (c : V →ₗ[ℂ] W) (x : V ⊗[ℂ] F) (ℓ : Module.Dual ℂ F) :
    tensorDualEvaluationEquiv W F (c.rTensor F x) ℓ = c (tensorDualEvaluationEquiv V F x ℓ) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem tensorAdjunction_postcomp
    {i : P.RelativePairHom Q} (hi : i.IsGeometric)
    {T V F : ModuleRep.{u', v', w} Q} {W : ModuleRep.{u, v, w} P} [FiniteDimensional ℂ F.Space]
    (c : V.Space →ₗ[ℂ] W.Space) (g : T.Space →ₗ[ℂ] V.Space ⊗[ℂ] F.Space) :
    ModuleRep.tensorAdjunction (T.restrictAlong i hi) W (F.restrictAlong i hi) ((c.rTensor F.Space).comp g) =
      c.comp (ModuleRep.tensorAdjunction T V F g) := by
  apply TensorProduct.ext'
  intro x ℓ
  simp only [LinearMap.comp_apply, ModuleRep.tensorAdjunction_tmul]
  exact tensorEvaluation_rTensor c (g x) ℓ

/-- Tensoring by a finite-dimensional module commutes with the right adjoint
to geometric restriction, with the original counit tensored by the identity. -/
def CoinductionTensorStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    (K' : Type u') [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K']
    (L' : Type v') [LieRing L'] [LieAlgebra ℂ L']
    (P : HarishChandraPair K L) (Q : HarishChandraPair K' L') (i : P.RelativePairHom Q)
    (W : ModuleRep.{u, v, w} P) (V F : ModuleRep.{u', v', w} Q) [FiniteDimensional ℂ F.Space]
    (c : V.Space →ₗ[ℂ] W.Space)
    (hOneP : ∀ γ a, P.IsTangent γ a → γ 0 = 1)
    (hOneQ : ∀ γ a, Q.IsTangent γ a → γ 0 = 1)
    (_hInvP : ∀ γ a, P.IsTangent γ a → P.IsTangent (fun t => (γ t)⁻¹) (-a))
    (_hInvQ : ∀ γ a, Q.IsTangent γ a → Q.IsTangent (fun t => (γ t)⁻¹) (-a))
    (h : ModuleRep.IsRightAdjointValue i W V c),
    ModuleRep.IsRightAdjointValue i (W.tensorProduct (F.restrictAlong i h.1) hOneP)
      (V.tensorProduct F hOneQ) (c.rTensor F.Space)

theorem coinductionTensor : CoinductionTensorStatement.{u, v, u', v', w} := by
  intro K _ _ _ L _ _ K' _ _ _ L' _ _ P Q i W V F _ c hOneP hOneQ hInvP hInvQ h
  let Fp := F.restrictAlong i h.1
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro k z
    induction z using TensorProduct.inductionOn with
    | tmul v f =>
      change c.rTensor F.Space (tensorKRepresentation V.groupAction F.groupAction (i.groupHom k)
        (v ⊗ₜ[ℂ] f)) = tensorKRepresentation W.groupAction Fp.groupAction k
          (c.rTensor F.Space (v ⊗ₜ[ℂ] f))
      simp only [tensorKRepresentation_tmul, LinearMap.rTensor_tmul, h.2.1]
      rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro a z
    induction z using TensorProduct.inductionOn with
    | tmul v f =>
      change c.rTensor F.Space (tensorLieAction V.lieAction F.lieAction (i.lieHom a)
        (v ⊗ₜ[ℂ] f)) = tensorLieAction W.lieAction Fp.lieAction a (c.rTensor F.Space (v ⊗ₜ[ℂ] f))
      simp only [tensorLieAction_tmul, LinearMap.rTensor_tmul, map_add, h.2.2.1]
      rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro T f hfK hfL
    let Tp := T.restrictAlong i h.1
    let Dp := Fp.finiteDual hInvP
    let D := F.finiteDual hInvQ
    let Tp' := Tp.tensorProduct Dp hOneP
    let T' := T.tensorProduct D hOneQ
    have hDK (k : K) : Dp.groupAction k = D.groupAction (i.groupHom k) := by
      ext ℓ x
      change ℓ (F.groupAction (i.groupHom k⁻¹) x) = ℓ (F.groupAction (i.groupHom k)⁻¹ x)
      rw [map_inv]
    have hTK (k : K) : Tp'.groupAction k = T'.groupAction (i.groupHom k) := by
      change TensorProduct.map (T.groupAction (i.groupHom k)) (Dp.groupAction k) =
        TensorProduct.map (T.groupAction (i.groupHom k)) (D.groupAction (i.groupHom k))
      rw [hDK]
    let a := ModuleRep.tensorAdjunction Tp W Fp f
    have hA : Tp'.Intertwines W a :=
      (ModuleRep.pairModuleTensorAdjunction K L P Tp W Fp hOneP hInvP f).mp ⟨hfK, hfL⟩
    have hAK k x : a (T'.groupAction (i.groupHom k) x) = W.groupAction k (a x) := by
      rw [← hTK]
      exact hA.1 k x
    obtain ⟨b, ⟨hb, hbEq⟩, hUnique⟩ := h.2.2.2 T' a hAK hA.2
    let ev := ModuleRep.tensorAdjunction T V F
    let g := ev.symm b
    have hg : ev g = b := ev.apply_symm_apply b
    have hgIntertwines : T.Intertwines (V.tensorProduct F hOneQ) g := by
      apply (ModuleRep.pairModuleTensorAdjunction K' L' Q T V F hOneQ hInvQ g).mpr
      change T'.Intertwines V (ev g)
      rwa [hg]
    have hgFact : (c.rTensor F.Space).comp g = f := by
      apply (ModuleRep.tensorAdjunction Tp W Fp).injective
      rw [tensorAdjunction_postcomp h.1]
      change c.comp (ev g) = a
      rw [hg]
      exact hbEq
    refine ⟨g, ⟨hgIntertwines, hgFact⟩, ?_⟩
    intro g' hg'
    have hgT : T'.Intertwines V (ev g') :=
      (ModuleRep.pairModuleTensorAdjunction K' L' Q T V F hOneQ hInvQ g').mp hg'.1
    have hgF : c.comp (ev g') = a := by
      rw [← tensorAdjunction_postcomp h.1, hg'.2]
    apply ev.injective
    exact (hUnique _ ⟨hgT, hgF⟩).trans hg.symm

#check CoinductionTensorStatement

end Langlands.Archimedean.HarishChandraPair
