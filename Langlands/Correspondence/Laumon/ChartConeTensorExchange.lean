import Langlands.CategoryTheory.DerivedUnitConeTensorExchange
import Langlands.Correspondence.Laumon.ChartConeChange
import Langlands.Correspondence.Laumon.ChartConeTensor
import Langlands.Tactic.KernelCongr

/-!
# Exchange of the tensor comparisons of the cone triangles of the pro-étale specialization unit
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone Langlands.DerivedTensorCone

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

attribute [local instance 50000] derivedTensorMonoidalUpperStar

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The tensorator of the pullback of module objects on cochain complexes is built degreewise
from the tensorator of the pullback. -/
theorem isDegreewiseTensorator_upperStar : IsDegreewiseTensorator ((f)^*⟦Λ⟧) := by
  intro K L p q n h
  exact Functor.ιTensorObj_mapCochainComplexμIso_hom_f ((f)^*⟦Λ⟧) K L p q n h

end Pullback

section Square

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- A comparison `G₁ ≅ h₁^* = h₂^* ≅ G₂` of lax monoidal functors, built from isomorphisms
`c₁ : h₁^* ≅ G₁` and `c₂ : h₂^* ≅ G₂` compatible with the tensorators and an equality
`h₁ = h₂`, is compatible with the tensorators. -/
theorem upperStarCongr_trans_tensor {h₁ h₂ : X' ⟶ Y} (e : h₁ = h₂)
    (p : (h₁)^*⟦Λ⟧ = (h₂)^*⟦Λ⟧)
    {G₁ G₂ : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj Λ Y) ⥤
      CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X') Ab.{u + 1}) (condensedRingObj Λ X')}
    [G₁.LaxMonoidal] [G₂.LaxMonoidal] (c₁ : (h₁)^*⟦Λ⟧ ≅ G₁) (c₂ : (h₂)^*⟦Λ⟧ ≅ G₂)
    (hc₁ : ∀ A B, (c₁.hom.app A ⊗ₘ c₁.hom.app B) ≫ Functor.LaxMonoidal.μ G₁ A B =
      Functor.LaxMonoidal.μ (h₁)^*⟦Λ⟧ A B ≫ c₁.hom.app (A ⊗ B))
    (hc₂ : ∀ A B, (c₂.hom.app A ⊗ₘ c₂.hom.app B) ≫ Functor.LaxMonoidal.μ G₂ A B =
      Functor.LaxMonoidal.μ (h₂)^*⟦Λ⟧ A B ≫ c₂.hom.app (A ⊗ B))
    (A B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)) :
    Functor.LaxMonoidal.μ G₁ A B ≫
        (c₁.symm ≪≫ eqToIso p ≪≫ c₂).hom.app (A ⊗ B) =
      ((c₁.symm ≪≫ eqToIso p ≪≫ c₂).hom.app A ⊗ₘ
          (c₁.symm ≪≫ eqToIso p ≪≫ c₂).hom.app B) ≫
        Functor.LaxMonoidal.μ G₂ A B := by
  subst e
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [← cancel_epi (c₁.hom.app A ⊗ₘ c₁.hom.app B), reassoc_of% (hc₁ A B),
    Iso.hom_inv_id_app_assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app_assoc, hc₂]

/-- The comparison `g^* ⋙ f'^* ≅ f^* ⋙ g'^*` of a commutative square of schemes is compatible
with the tensorators of the composite pullbacks. -/
theorem upperStarSquareComparison_hom_app_tensor (sq : CommSq g' f' f g)
    (A B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)) :
    Functor.LaxMonoidal.μ ((f')^*⟦Λ⟧) ((g)^*⟦Λ⟧.obj A) ((g)^*⟦Λ⟧.obj B) ≫
        (f')^*⟦Λ⟧.map (Functor.LaxMonoidal.μ ((g)^*⟦Λ⟧) A B) ≫
        (upperStarSquareComparison Λ sq).hom.app (A ⊗ B) =
      ((upperStarSquareComparison Λ sq).hom.app A ⊗ₘ
          (upperStarSquareComparison Λ sq).hom.app B) ≫
        Functor.LaxMonoidal.μ ((g')^*⟦Λ⟧) ((f)^*⟦Λ⟧.obj A) ((f)^*⟦Λ⟧.obj B) ≫
        (g')^*⟦Λ⟧.map (Functor.LaxMonoidal.μ ((f)^*⟦Λ⟧) A B) := by
  obtain ⟨p, hp⟩ : ∃ p, upperStarSquareComparison Λ sq =
      (upperStarComp Λ f' g).symm ≪≫ eqToIso p ≪≫ upperStarComp Λ g' f := ⟨_, rfl⟩
  have H := upperStarCongr_trans_tensor Λ sq.w.symm p (upperStarComp Λ f' g)
    (upperStarComp Λ g' f)
    (fun A B => by
      rw [Functor.LaxMonoidal.comp_μ]
      exact upperStarComp_hom_app_tensor_μ Λ f' g A B)
    (fun A B => by
      rw [Functor.LaxMonoidal.comp_μ]
      exact upperStarComp_hom_app_tensor_μ Λ g' f A B) A B
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc] at H
  rw [hp]
  exact H

end Square

section TwoSquares

variable {T₁ S₁ G₁ T₂ S₂ G₂ : Scheme.{u}} (i₁ : S₁ ⟶ T₁) (j₁ : G₁ ⟶ T₁) (i₂ : S₂ ⟶ T₂)
  (j₂ : G₂ ⟶ T₂) {fT : T₂ ⟶ T₁} {fS : S₂ ⟶ S₁} {fG : G₂ ⟶ G₁} [WeaklyEtale fT]
  (sqi : CommSq i₂ fS fT i₁) (sqj : CommSq fG j₂ j₁ fT)

set_option maxHeartbeats 1000000 in
/-- **Exchange of the tensor comparisons of the cone triangles of `genUnit`.** On third vertices,
the exchange `genMapExchange` along a morphism of specialization squares carries the tensor
comparison `unitConeTensorHom` of the first square at `(X, Y)` to the tensor comparison of the
second square at `(Lf_T^* X, Lf_T^* Y)`, with the pullback comparison `pullbackSquareComparison` of
`sqi` on the second factor and the tensorator of `Lf_T^*`. -/
theorem genMapExchange_tensor_hom₃_unfolded
    (X Y : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₁) Ab.{u + 1})
      (condensedRingObj Λ T₁))) :
    Functor.LaxMonoidal.μ L((fS)^*⟦Λ⟧) ((derivedConeTriangle (genUnit Λ i₁ j₁)).obj X).obj₃
        (L((i₁)^*⟦Λ⟧).obj Y) ≫
      L((fS)^*⟦Λ⟧).map (((unitConeTensorHom (upperStarLowerStarAdjunction Λ j₁)
        (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)).app X).app Y).hom₃ ≫
      ((derivedConeTriangleExchange (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂) ((fT)^*⟦Λ⟧) ((fS)^*⟦Λ⟧)
    (upperStarSquareComparison Λ sqi).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj))
    (unitExchange_comm _ _ _ _) (upperStarQIso Λ fT) (upperStarQIso Λ fS)).app (X ⊗ Y)).hom₃ =
    (((derivedConeTriangleExchange (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂) ((fT)^*⟦Λ⟧) ((fS)^*⟦Λ⟧)
    (upperStarSquareComparison Λ sqi).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj))
    (unitExchange_comm _ _ _ _) (upperStarQIso Λ fT) (upperStarQIso Λ fS)).app X).hom₃ ⊗ₘ
        (pullbackSquareComparison Λ sqi).hom.app Y) ≫
      (((unitConeTensorHom (upperStarLowerStarAdjunction Λ j₂)
        (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit)).app (L((fT)^*⟦Λ⟧).obj X)).app
          (L((fT)^*⟦Λ⟧).obj Y)).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
        (Functor.LaxMonoidal.μ L((fT)^*⟦Λ⟧) X Y)).hom₃ := by
  refine unitConeTensorHom_exchange_hom₃ (upperStarLowerStarAdjunction Λ j₁)
    (upperStarLowerStarAdjunction Λ j₂) (upperStarSquareComparison Λ sqi).hom
    (upperStarSquareComparison Λ sqj) (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit) (upperStarQIso Λ fT) (upperStarQIso Λ fS)
    (pullbackSquareComparison Λ sqi).hom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ X Y
  · exact isDegreewiseTensorator_upperStar Λ fS
  · exact isDegreewiseTensorator_upperStar Λ i₁
  · exact isDegreewiseTensorator_upperStar Λ i₂
  · exact isDegreewiseTensorator_upperStar Λ fT
  · exact isDegreewiseTensorator_upperStar Λ fG
  · exact isDegreewiseTensorator_upperStar Λ j₁
  · exact isDegreewiseTensorator_upperStar Λ j₂
  · intro X Y
    kexact upperStarSquareComparison_hom_app_tensor Λ sqi X Y
  · intro X Y
    rw [← upperStarSquareComparison_flip_hom Λ sqj]
    kexact upperStarSquareComparison_hom_app_tensor Λ sqj.flip X Y
  · intro A B
    kexact (objQIso_tensor_of_laxSquare ((fS)^*⟦Λ⟧)
      (asIso ((fS)^*⟦Λ⟧).leftDerivedFunctorCounit)
      (leftDerivedUpperStarTensor_laxSquare Λ fS) A B).symm
  · intro A B
    kexact (objQIso_tensor_of_laxSquare ((fT)^*⟦Λ⟧)
      (asIso ((fT)^*⟦Λ⟧).leftDerivedFunctorCounit)
      (leftDerivedUpperStarTensor_laxSquare Λ fT) A B).symm
  · intro P
    exact kFlat_upperStar_mapHomologicalComplex_obj Λ fT P.2
  · intro P
    kexact fstRealization_upperStarSquareComparison Λ i₁ i₂ sqi P.obj

end TwoSquares

end Langlands.Henniart.Laumon
