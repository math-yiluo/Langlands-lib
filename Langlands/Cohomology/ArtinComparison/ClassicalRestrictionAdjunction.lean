import Langlands.Cohomology.ArtinComparison.ClassicalBaseChange
import Langlands.Cohomology.ArtinComparison.ClassicalSiteRestrictionMate
import Langlands.Geometry.EtaleInverseImageRestrictionCoherence

/-! # Compatibility of the classical adjunction with étale restriction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.EtaleDerivedSections (ModuleSheaf)
open Langlands.Shimura.Coefficients (etaleObjectPullback)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (U : X.left.Etale)

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "P" => TopCat.LocalHomeomorphOver.pullbackSiteMap
  ((classicalSiteMap X).obj U).hom

private instance : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

variable (R : Type) [CommRing R]

set_option hygiene false in
local notation "A" => (classicalSiteMap X).obj U
set_option hygiene false in
local notation "M" => ModuleCat.{0} R
set_option hygiene false in
local notation "ET" => TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) (M)
set_option hygiene false in
local notation "ES" => TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints Y) (M)
set_option hygiene false in
local notation "L" => TopCat.LocalHomeomorphOver.post (A).hom (A).prop
set_option hygiene false in
local notation "G" => TopCat.LocalHomeomorphOver.siteRestriction (A).hom (A).prop R
set_option hygiene false in
local notation "t" => TopCat.LocalHomeomorphOver.restrictionPushforwardAdjunction (A).hom (A).prop R
set_option hygiene false in
local notation "p" => Langlands.Geometry.EtaleInverseImage.restrictionGeometricAdjunction U.hom (M)
set_option hygiene false in
local notation "restrictEt" => Langlands.Geometry.EtalePullback.restriction U.hom (M)
set_option hygiene false in
local notation "pushCl" => TopCat.LocalHomeomorphOver.pushforward (A).hom (A).prop R
set_option hygiene false in
local notation "b" => TopCat.LocalHomeomorphOver.postPullbackAdjunction (A).hom (A).prop
set_option hygiene false in
local notation "a" => Langlands.Geometry.EtalePullback.siteMapPullbackAdjunction U.hom
set_option hygiene false in
local notation "post" => Langlands.Geometry.EtalePullback.siteMap U.hom

set_option maxHeartbeats 800000 in
private theorem directImageBaseChangeIso_counit (H : TopologicalDerivedSections.ModuleSheaf
    (complexPoints Y) R) :
    (restrictEt).map ((directImageBaseChangeIso X U R).hom.app H) ≫
        (p).counit.app ((directImage Y R).obj H) =
      (siteRestrictionDirectImageIso X U R).hom.app ((pushCl).obj H) ≫
        (directImage Y R).map ((t).counit.app H) := by
  have : (P).IsContinuous (TopCat.LocalHomeomorphOver.topology (complexPoints X))
      (TopCat.LocalHomeomorphOver.topology (complexPoints Y)) :=
    TopCat.LocalHomeomorphOver.pullbackSiteMap_isContinuous (A).hom (A).prop
  have : (L).IsContinuous (TopCat.LocalHomeomorphOver.topology (complexPoints Y))
      (TopCat.LocalHomeomorphOver.topology (complexPoints X)) :=
    TopCat.LocalHomeomorphOver.post_isContinuous (A).hom (A).prop
  let Z := (ES).functor.obj H
  let B := (P).sheafPushforwardContinuous (M)
    (TopCat.LocalHomeomorphOver.topology (complexPoints X))
    (TopCat.LocalHomeomorphOver.topology (complexPoints Y))
  let Z' := B.obj Z
  let H' := (ET).inverse.obj Z'
  let K := (G).obj ((ET).functor.obj H')
  let σ := (b).sheafPushforwardContinuous (E := M)
    (TopCat.LocalHomeomorphOver.topology (complexPoints Y))
    (TopCat.LocalHomeomorphOver.topology (complexPoints X))
  let ω := (ET).counitIso.hom.app Z'
  let k : K ⟶ Z := (G).map ω ≫ σ.counit.app Z
  have hk : (t).counit.app H = (ES).inverse.map k ≫ (ES).unitIso.inv.app H := by
    change ((ET).toAdjunction.comp (σ.comp (ES).symm.toAdjunction)).counit.app H = _
    rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app]
    change (ES).inverse.map ((G).map ω) ≫
      ((ES).inverse.map (σ.counit.app Z) ≫ (ES).unitIso.inv.app H) =
        (ES).inverse.map ((G).map ω ≫ σ.counit.app Z) ≫ (ES).unitIso.inv.app H
    rw [Functor.map_comp, Category.assoc]
  have hk' : (ES).counitIso.inv.app K ≫ (ES).functor.map ((t).counit.app H) = k := by
    have hn : (ES).counitIso.inv.app K ≫ (ES).functor.map ((ES).inverse.map k) =
        k ≫ (ES).counitIso.inv.app Z := ((ES).counitIso.inv.naturality k).symm
    rw [hk, Functor.map_comp, ← (ES).counit_app_functor, ← Category.assoc, hn]
    change (k ≫ (ES).counitIso.inv.app Z) ≫ (ES).counitIso.hom.app Z = k
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id k
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  let V := W.unop
  let V' := (classicalSiteMap Y).obj V
  let W' := (classicalSiteMap X).obj ((post).obj V)
  let e := (classicalSiteMapBaseChangeIso X U).hom.app ((post).obj V)
  let g := (classicalSiteMap Y).map ((a).unit.app V)
  let j := (classicalSiteMapPostIso X U).hom.app V
  let l := (b).unit.app V'
  have hsite : g ≫ e = l ≫ (P).map j := classicalSiteMapBaseChangeIso_unit X U V
  have hK : ((ES).counitIso.inv.app K).hom.app (op V') ≫
        ((ES).functor.map ((t).counit.app H)).hom.app (op V') =
      ω.hom.app (op ((L).obj V')) ≫ Z.obj.map l.op := by
    exact congr_app (congrArg InducedCategory.Hom.hom hk') (op V')
  have hω : ((ET).functor.obj H').obj.map j.op ≫ ω.hom.app (op ((L).obj V')) =
      ω.hom.app (op W') ≫ Z.obj.map ((P).map j).op := ω.hom.naturality j.op
  change (ω.hom.app (op W') ≫ Z.obj.map e.op) ≫ Z.obj.map g.op =
    (((ET).functor.obj H').obj.map j.op ≫ ((ES).counitIso.inv.app K).hom.app (op V')) ≫
      ((ES).functor.map ((t).counit.app H)).hom.app (op V')
  rw [Category.assoc, Category.assoc, hK, reassoc_of% hω,
    ← Z.obj.map_comp, ← Z.obj.map_comp, ← op_comp, ← op_comp, hsite]

private theorem directImageBaseChangeIso_mate :
    mateEquiv (t) (p) (siteRestrictionDirectImageIso X U R).hom =
      (directImageBaseChangeIso X U R).hom := by
  apply NatTrans.ext
  funext H
  apply ((p).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit]
  exact (mateEquiv_counit (t) (p) (siteRestrictionDirectImageIso X U R).hom H).trans
    (directImageBaseChangeIso_counit X U R H).symm

private theorem leftAdjointUniq_inv_conjugate {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (e : R₁ ≅ R₂) :
    ((adj₁.ofNatIsoRight e).leftAdjointUniq adj₂).inv =
      (conjugateEquiv adj₁ adj₂).symm e.hom := by
  apply NatTrans.ext
  funext F
  apply (adj₂.homEquiv _ _).injective
  rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    ← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_id, Adjunction.homEquiv_unit]
  exact unit_conjugateEquiv_symm adj₁ adj₂ e.hom F

set_option maxHeartbeats 650000 in
/-- The unit of classical inverse image commutes with étale restriction. -/
theorem inverseImageRestrictionIso_unit (F : ModuleSheaf X.left R) :
    (restrictEt).map ((adjunction X R).unit.app F) ≫
        (siteRestrictionDirectImageIso X U R).hom.app ((inverseImage X R).obj F) ≫
        (directImage Y R).map ((inverseImageRestrictionIso X U R).hom.app F) =
      (adjunction Y R).unit.app ((restrictEt).obj F) := by
  have h := unit_mateEquiv_symm (adjunction X R) (adjunction Y R)
    (siteRestrictionDirectImageIso X U R).hom F
  have he : (inverseImageRestrictionIso X U R).inv =
      (mateEquiv (adjunction X R) (adjunction Y R)).symm
        (siteRestrictionDirectImageIso X U R).hom := by
    change ((Adjunction.ofNatIsoRight ((adjunction X R).comp (t))
      (directImageBaseChangeIso X U R)).leftAdjointUniq ((p).comp (adjunction Y R))).inv = _
    rw [leftAdjointUniq_inv_conjugate, ← directImageBaseChangeIso_mate X U R]
    have hmate := iterated_mateEquiv_conjugateEquiv_symm
      (adjunction X R) (adjunction Y R) (p) (t) (directImageBaseChangeIso X U R).hom
    rw [← directImageBaseChangeIso_mate X U R, Equiv.symm_apply_apply] at hmate
    exact hmate.symm
  rw [← he] at h
  simp only [Functor.id_obj] at h
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  let η := (adjunction Y R).unit.app ((restrictEt).obj F)
  let H := (inverseImage Y R).obj ((restrictEt).obj F)
  exact (congrArg (η ≫ ·) ((directImage Y R).map_id H)).trans (Category.comp_id η)

end Langlands.Cohomology.ArtinComparison
