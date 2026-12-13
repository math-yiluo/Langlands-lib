import Langlands.Geometry.LambdaAdicIntegralLevelCohomology
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ContinuousMapSections
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LisseLatticeTransition

/-!
# Pullback and abelian cohomology of integral coefficients
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Abelian
open _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open _root_.CategoryTheory.Functor.LaxMonoidal _root_.CategoryTheory.MonObj
open EtaleProEtaleCohomologyComparison

attribute [local instance 30000] cohomologyPullbackReductionDerived
attribute [local instance high] hasExt_sheafProEtAb

private abbrev AbSheaf (X : Scheme.{u}) := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}
/-- The monoidal unit of abelian pro-étale sheaves maps to the constant integer sheaf
by the unit isomorphism of sheafification. -/
abbrev abUnitToConstantInt (X : Scheme.{u}) :
    𝟙_ (AbSheaf X) ⟶ ProEtale.constantIntSheaf X :=
  ε (presheafToSheaf (Scheme.ProEt.topology X) Ab.{u + 1})

private theorem unitHomEval_abUnitToConstantInt_comp {X : Scheme.{u}}
    {N : AbSheaf X} (z : ProEtale.constantIntSheaf X ⟶ N) :
    Sheaf.unitHomEval (Scheme.ProEt.mk (𝟙 X)) (abUnitToConstantInt X ≫ z) =
      ProEtale.constantIntSheafHomAddEquiv N z := by
  let J := Scheme.ProEt.topology X
  let T := Scheme.ProEt.mk (𝟙 X)
  let adj := sheafificationAdjunction J Ab.{u + 1}
  have h : ε (sheafToPresheaf J Ab.{u + 1}) ≫
      (sheafToPresheaf J Ab.{u + 1}).map (abUnitToConstantInt X) =
    adj.unit.app (𝟙_ (X.ProEtᵒᵖ ⥤ Ab.{u + 1})) := by
    rw [← adj.unit_app_unit_comp_map_η, Category.assoc, ← Functor.map_comp,
      Functor.Monoidal.η_ε]
    exact (congrArg (fun t ↦ adj.unit.app _ ≫ t)
      ((sheafToPresheaf J Ab.{u + 1}).map_id _)).trans (Category.comp_id _)
  simp only [ProEtale.constantIntSheafHomAddEquiv, AddEquiv.trans_apply,
    Adjunction.homAddEquiv_apply, constantSheafAdj_homEquiv_apply]
  exact congrArg (fun (a : (𝟙_ (X.ProEtᵒᵖ ⥤ Ab.{u + 1})) ⟶ _) ↦
    (a.app (op T) ≫ z.hom.app (op T)) (ULift.up 1)) h

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

private abbrev abPull := ProEtale.upperStar Ab.{u + 1} f
private abbrev abPush := ProEtale.lowerStar Ab.{u + 1} f

private theorem abUnitToConstantInt_upperStar :
    (abUnitToConstantInt Y) ≫ (ProEtale.upperStarConstantIntIso f).hom =
      ε (abPull f) ≫ (abPull f).map (abUnitToConstantInt X) := by
  let adj := ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} f
  let z := ProEtale.upperStarConstantIntIso f
  have hr : abUnitToConstantInt X ≫ ProEtale.constantIntSheafToLowerStar f =
      ε (abPush f) ≫ (abPush f).map (abUnitToConstantInt Y) := by
    apply Sheaf.unitHomEval_injective (Scheme.ProEt.isTerminalMkId X)
    rw [unitHomEval_abUnitToConstantInt_comp, ProEtale.unitHomEval_ε_comp_lowerStar_map,
      ← Category.comp_id (abUnitToConstantInt Y), unitHomEval_abUnitToConstantInt_comp,
      ProEtale.constantIntSheafToLowerStar, AddEquiv.apply_symm_apply]
    rw [(Scheme.ProEt.isTerminalMkId Y).hom_ext (ProEtale.overPullbackObjMkIdIso f).hom
      ((Scheme.ProEt.isTerminalMkId Y).from _)]
  have h := adj.ε_comp_map_comp_homEquiv_symm_eq _ _ _ hr
  have hz := unit_app_upperStarConstantIntIso_inv f
  change adj.homEquiv _ _ z.inv = _ at hz
  rw [← hz, Equiv.symm_apply_apply] at h
  apply (cancel_mono z.inv).1
  change (abUnitToConstantInt Y ≫ z.hom) ≫ z.inv = _
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

local notation "Λ₀" => Profinite.integersRingObj ℓ P.stage
local notation "I" Z => Mod (AbSheaf Z) (integralRing P Z)
local notation "U" Z => Mod.regular (integralRing P Z)
local notation "V" Z => Mod.forget (D := AbSheaf Z) (integralRing P Z)
local notation "L" => upperStar Λ₀ f
local notation "ξ" => upperStarForgetIso Λ₀ f

private theorem abUnit_comp_integralAbelianUnit (Z : Scheme.{u}) :
    abUnitToConstantInt Z ≫ integralAbelianUnit P Z = η[integralRing P Z] := by
  unfold integralAbelianUnit
  exact (asIso (abUnitToConstantInt Z)).hom_inv_id_assoc _

private theorem map_monoid_unit_comp {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {R : C} {S : D} [MonObj R] [MonObj S]
    (g : F.obj R ⟶ S) (hg : let _ := F.monObjObj R; IsMonHom g) :
    ε F ≫ F.map (η[R]) ≫ g = η[S] := by
  let _ := F.monObjObj R
  let _ : IsMonHom g := hg
  exact (Category.assoc _ _ _).symm.trans (IsMonHom.one_hom g)

/-- Inverse image of the class of `1` agrees with the class of `1` on the pulled-back
regular module. -/
theorem integralAbelianUnit_upperStar :
    (ProEtale.upperStarConstantIntIso f).hom ≫ (abPull f).map (integralAbelianUnit P X) ≫
        (ξ).hom.app (U X) =
      integralAbelianUnit P Y ≫ (V Y).map (upperStarObjRegularIso Λ₀ f).inv := by
  apply (cancel_mono ((V Y).map (upperStarObjRegularIso Λ₀ f).hom)).1
  apply (cancel_epi (abUnitToConstantInt Y)).1
  have hc : (ξ).hom.app (U X) ≫ (V Y).map (upperStarObjRegularIso Λ₀ f).hom =
      ProEtale.condensedPullbackHom Λ₀ f :=
    extendUnitHom_upperStarObjRegularIso_hom (Λ := Λ₀) f
  have hunit := map_monoid_unit_comp (abPull f) (ProEtale.condensedPullbackHom Λ₀ f)
    (ProEtale.isMonHom_condensedPullbackHom Λ₀ f)
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id, abUnit_comp_integralAbelianUnit]
  rw [reassoc_of% (abUnitToConstantInt_upperStar f), ← Functor.map_comp_assoc,
    abUnit_comp_integralAbelianUnit, hc]
  exact hunit

section ExactFunctors

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasExt.{v₁} A] [HasExt.{v₂} B] [HasExt.{v₃} C] [HasExt.{v₄} D] [EnoughInjectives A]
  {I₁ : A ⥤ B} {I₂ : C ⥤ D} {F₁ : A ⥤ C} {F₂ : B ⥤ D}
  [I₁.Additive] [PreservesFiniteLimits I₁] [PreservesFiniteColimits I₁]
  [I₂.Additive] [PreservesFiniteLimits I₂] [PreservesFiniteColimits I₂]
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]

private theorem ext_pullback_square
    (τ : I₁ ⋙ F₂ ⟶ F₁ ⋙ I₂) {M N : A} {M' N' : C} {Z : B} {Z' : D}
    (v : Z ⟶ I₁.obj M) (v' : Z' ⟶ I₂.obj M') (c : Z' ⟶ F₂.obj Z)
    (e : M' ⟶ F₁.obj M) (d : F₁.obj N ⟶ N') (q : ℕ) (x : Ext M N q)
    (hu : c ≫ F₂.map v ≫ τ.app M = v' ≫ I₂.map e) :
    (F₂.mapExtComp c (I₁.obj N) q (I₁.mapExtComp v N q x)).comp
        (Ext.mk₀ (τ.app N ≫ I₂.map d)) (add_zero q) =
      I₂.mapExtComp v' N' q ((F₁.mapExtComp e N q x).comp (Ext.mk₀ d) (add_zero q)) := by
  have h₁ := mapExtComp_mapExtComp I₁ F₂ v c N q x
  have h₂ := mapExtComp_mapExtComp F₁ I₂ e v' N q x
  rw [h₁, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    mapExtComp_comp_mk₀_app, Category.assoc, hu, ← h₂,
    Functor.mapExtComp_comp_mk₀]

end ExactFunctors

/-- The Ext comparison for integral modules commutes with inverse image and a map of
coefficients after inverse image. -/
theorem integralExtToProEtaleH_pullback {N : I X} {N' : I Y} (d : (L).obj N ⟶ N')
    (q : ℕ) (x : Ext (U X) N q) :
    Sheaf.H.map ((ξ).hom.app N ≫ (V Y).map d) q
      (ProEtale.cohomologyMap f _ q (integralExtToProEtaleH P X N q x)) =
    integralExtToProEtaleH P Y N' q
      (((L).mapExtComp (upperStarObjRegularIso Λ₀ f).inv N q x).comp (Ext.mk₀ d) (add_zero q)) := by
  have h := ext_pullback_square (ξ).hom (integralAbelianUnit P X) (integralAbelianUnit P Y)
    (ProEtale.upperStarConstantIntIso f).hom (upperStarObjRegularIso Λ₀ f).inv d q x
    (integralAbelianUnit_upperStar f P)
  exact h

end Langlands.Geometry.LambdaAdicRealization
