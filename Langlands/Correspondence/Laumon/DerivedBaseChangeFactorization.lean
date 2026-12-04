import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import WeilConjectures.SixFunctors.NearbyCycles.ExchangeCoherence

/-!
# Base change when the vertical map is factored

An outer base-change map can be expressed using base change through the composite
vertical map and the counit for the second factor. This is the compatibility with
composing adjunctions, using the pullback composition isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 45000

section Mates

variable {X Y P Q W : Type*} [Category X] [Category Y] [Category P] [Category Q] [Category W]
  {L : Y ⥤ X} {R : X ⥤ Y} (adj : L ⊣ R)
  {Lc : Q ⥤ P} {Rc : P ⥤ Q} (ac : Lc ⊣ Rc)
  {Lₑ : W ⥤ Q} {Rₑ : Q ⥤ W} (ae : Lₑ ⊣ Rₑ)
  {Lq : W ⥤ P} {Rq : P ⥤ W} (aq : Lq ⊣ Rq)
  {U : X ⥤ P} {V : Y ⥤ W} {V₀ : Y ⥤ Q}
  (α : Lq ≅ Lₑ ⋙ Lc) (δ : V₀ ≅ V ⋙ Lₑ)
  (θ : V ⋙ Lq ≅ L ⋙ U) (θ₀ : V₀ ⋙ Lc ≅ L ⋙ U)

private theorem exchangeRight_factored_counit
    (β : R ⋙ V ⟶ U ⋙ Rq) (hβ : β = Adjunction.exchangeRight adj aq θ)
    (β₀ : R ⋙ V₀ ⟶ U ⋙ Rc) (hβ₀ : β₀ = Adjunction.exchangeRight adj ac θ₀)
    (ρ : Rq ≅ Rc ⋙ Rₑ) (hρ : ρ = (conjugateIsoEquiv (ae.comp ac) aq α).symm)
    (B : X)
    (hθ : Lc.map (δ.hom.app (R.obj B)) ≫ α.inv.app (V.obj (R.obj B)) ≫ θ.hom.app (R.obj B) =
      θ₀.hom.app (R.obj B)) :
    β₀.app B =
      δ.hom.app (R.obj B) ≫ Lₑ.map (β.app B) ≫
        Lₑ.map (𝟙 ((U ⋙ Rq).obj B)) ≫ Lₑ.map (ρ.hom.app (U.obj B)) ≫
        ae.counit.app (Rc.obj (U.obj B)) := by
  subst hβ hβ₀ hρ
  rw [Lₑ.map_id ((U ⋙ Rq).obj B), Category.id_comp]
  apply (ac.homEquiv _ _).symm.injective
  have h₀ := Adjunction.exchangeRight_app_comp_counit adj ac θ₀ B
  have h₁ := Adjunction.exchangeRight_app_comp_counit adj aq θ B
  have h₂ := conjugateEquiv_counit aq (ae.comp ac) α.inv (U.obj B)
  have h₃ := α.inv.naturality ((Adjunction.exchangeRight adj aq θ).app B)
  dsimp only [Functor.comp_map] at h₂ h₃
  simp only [Adjunction.homEquiv_counit, Iso.symm_hom, conjugateIsoEquiv_apply_inv,
    Functor.map_comp, Category.assoc, h₀]
  rw [← Adjunction.comp_counit_app ae ac, h₂, reassoc_of% h₃, h₁, reassoc_of% hθ]

end Mates

section Schemes

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y P Q W : Scheme.{u}} {p : X ⟶ Y} {c : P ⟶ Q} {e : Q ⟶ W} {u : P ⟶ X} {v : W ⟶ Y}

local notation "𝒟[" X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

private theorem pullbackSquareComparison_factored_vertical
    (sq : CommSq u (c ≫ e) p v) (sq₀ : CommSq u c p (e ≫ v)) (N : 𝒟[Y]) :
    L((c)^*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ e v).hom.app N) ≫
        (leftDerivedUpperStarComp Λ c e).inv.app (L((v)^*⟦Λ⟧).obj N) ≫
        (pullbackSquareComparison Λ sq).hom.app N = (pullbackSquareComparison Λ sq₀).hom.app N := by
  have hA := leftDerivedUpperStarComp_assoc_app Λ c e v N
  let ht : L(((c ≫ e) ≫ v)^*⟦Λ⟧).obj N = L((c ≫ (e ≫ v))^*⟦Λ⟧).obj N := by
    rw [Category.assoc]
  apply (cancel_epi (eqToHom ht ≫ (leftDerivedUpperStarComp Λ c (e ≫ v)).hom.app N)).1
  simp only [pullbackSquareComparison_hom_app, Category.assoc, ← reassoc_of% hA,
    Iso.hom_inv_id_app_assoc, eqToHom_trans_assoc]

/-- The base-change map to `Rc_* Lu^*` factors through base change along `q = c ≫ e`,
followed by the counit of `Le^* ⊣ Re_*`. The target pullback factors as `v₀ = e ≫ v`. -/
theorem baseChangeMap_factored_vertical {q : P ⟶ W} {v₀ : Q ⟶ Y}
    (hq : q = c ≫ e) (hv : e ≫ v = v₀) (sq : CommSq u q p v) (sq₀ : CommSq u c p v₀)
    (B : 𝒟[X]) :
    (baseChangeMap Λ sq₀).app B =
      (leftDerivedUpperStarCompOfEq Λ hv).hom.app (R((p)_*⟦Λ⟧).obj B) ≫
        L((e)^*⟦Λ⟧).map ((baseChangeMap Λ sq).app B) ≫
        L((e)^*⟦Λ⟧).map (eqToHom (congrArg (fun q ↦ (R((q)_*⟦Λ⟧)).obj (L((u)^*⟦Λ⟧).obj B)) hq)) ≫
        L((e)^*⟦Λ⟧).map ((rightDerivedLowerStarComp Λ c e).inv.app (L((u)^*⟦Λ⟧).obj B)) ≫
        (derivedUpperStarLowerStarAdjunction Λ e).counit.app
          (R((c)_*⟦Λ⟧).obj (L((u)^*⟦Λ⟧).obj B)) := by
  subst hq hv
  simp only [eqToHom_refl]
  exact exchangeRight_factored_counit
    (derivedUpperStarLowerStarAdjunction Λ p) (derivedUpperStarLowerStarAdjunction Λ c)
    (derivedUpperStarLowerStarAdjunction Λ e) (derivedUpperStarLowerStarAdjunction Λ (c ≫ e))
    (leftDerivedUpperStarComp Λ c e) (leftDerivedUpperStarCompOfEq Λ (rfl : e ≫ v = e ≫ v))
    (pullbackSquareComparison Λ sq) (pullbackSquareComparison Λ sq₀)
    (baseChangeMap Λ sq) rfl (baseChangeMap Λ sq₀) rfl (rightDerivedLowerStarComp Λ c e).symm rfl B
    (pullbackSquareComparison_factored_vertical Λ sq sq₀ _)

end Schemes

end Langlands.Henniart.Laumon
