import Langlands.Cohomology.ArtinComparison.ClassicalConstantUnitRestriction

/-! # Étale restriction on the local-homeomorphism site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Shimura.Coefficients Langlands.Shimura.Coefficients.SiteInverseImage
open Langlands.Geometry.EtalePullback
open Langlands.Geometry.EtaleDerivedSections (ModuleSheaf)

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.ArtinComparison

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "J(" X ")" => (X : Over (Spec (.of ℂ))).left.smallEtaleTopology
set_option hygiene false in
local notation "T(" X ")" => TopCat.LocalHomeomorphOver.topology (complexPoints X)
set_option hygiene false in
local notation "A(" X ")" => classicalSiteMap X
set_option hygiene false in
local notation "push(" X ")" => (A(X)).sheafPushforwardContinuous Mod J(X) T(X)

set_option hygiene false in
local notation "E(" X ")" => TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) Mod
set_option hygiene false in
local notation "L(" X ")" => inverseImage X R ⋙ (E(X)).functor
set_option hygiene false in
local notation "adj(" X ")" => inverseImageLocalHomeomorphAdjunction X R

/-- The Artin unit is independent of using opens or local homeomorphisms
for the classical sheaf category. -/
theorem inverseImageLocalHomeomorphAdjunction_unit_app (M : ModuleSheaf X.left R) :
    (adj(X)).unit.app M = (adjunction X R).unit.app M := by
  let E := E(X)
  let F := push(X)
  let η := (adjunction X R).unit.app M
  let V := (inverseImage X R).obj M
  simp only [inverseImageLocalHomeomorphAdjunction, Adjunction.ofNatIsoRight_unit,
    Adjunction.comp_unit_app, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom]
  change η ≫ F.map (E.functor.map (E.unit.app V)) ≫ F.map (E.counit.app (E.functor.obj V)) = η
  rw [← F.map_comp, E.functor_unit_comp]
  erw [F.map_id, Category.comp_id]

variable (U : X.left.Etale)

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "Q" => TopCat.LocalHomeomorphOver.post ((A(X)).obj U).hom ((A(X)).obj U).prop
set_option hygiene false in
local notation "post" => siteMap U.hom

private instance classicalLocalRestrictionUnit_locallyOfFiniteType : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

local instance classicalLocalRestrictionPostContinuous : (Q).IsContinuous T(Y) T(X) :=
  TopCat.LocalHomeomorphOver.post_isContinuous ((A(X)).obj U).hom ((A(X)).obj U).prop

local instance classicalLocalRestrictionEtalePostContinuous : (post).IsContinuous J(Y) J(X) :=
  siteMap_isContinuous U.hom

local instance classicalLocalRestrictionTargetContinuous : (A(Y)).IsContinuous J(Y) T(Y) :=
  inferInstanceAs ((classicalSiteMap Y).IsContinuous (Y).left.smallEtaleTopology
    (TopCat.LocalHomeomorphOver.topology (complexPoints Y)))

set_option hygiene false in
local notation "Q*" => (Q).sheafPushforwardContinuous Mod T(Y) T(X)
set_option hygiene false in
local notation "Ξ" => siteDirectImageSquareIso (J := J(X)) (J' := J(Y))
  (S := T(X)) (S' := T(Y)) (F := A(X)) (G := A(Y)) (E := post) (P := Q)
  (classicalSiteMapPostIso X U) R

set_option maxHeartbeats 1500000 in
/-- The ordinary restriction comparison transported to the site of local
homeomorphisms. -/
def classicalLocalHomeomorphRestrictionIso :
    L(X) ⋙ Q* ≅ restriction U.hom Mod ⋙ L(Y) := by
  let F := inverseImage X R
  let G := (E(X)).functor ⋙ Q*
  let B := (E(Y)).inverse
  let C := (E(Y)).functor
  exact Functor.associator F (E(X)).functor Q* ≪≫
    (Functor.rightUnitor (F ⋙ G)).symm ≪≫
    Functor.isoWhiskerLeft (F ⋙ G) (E(Y)).counitIso.symm ≪≫
    (Functor.associator (F ⋙ G) B C).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator F G B) C ≪≫
    Functor.isoWhiskerRight (inverseImageRestrictionIso X U R) C ≪≫
    Functor.associator (restriction U.hom Mod) (inverseImage Y R) C

/-- The unit on the full classical site commutes with the restriction
comparison, using the site square of the two postcomposition functors. -/
theorem classicalLocalHomeomorphRestrictionIso_unit (M : ModuleSheaf X.left R) :
    (restriction U.hom Mod).map ((adj(X)).unit.app M) ≫
        (Ξ).hom.app ((L(X)).obj M) ≫
        (push(Y)).map ((classicalLocalHomeomorphRestrictionIso X R U).hom.app M) =
      (adj(Y)).unit.app ((restriction U.hom Mod).obj M) := by
  rw [inverseImageLocalHomeomorphAdjunction_unit_app, inverseImageLocalHomeomorphAdjunction_unit_app]
  let V := ((L(X)) ⋙ Q*).obj M
  let e := (inverseImageRestrictionIso X U R).hom.app M
  have h := inverseImageRestrictionIso_unit X U R M
  have hp : (siteRestrictionDirectImageIso X U R).hom.app ((inverseImage X R).obj M) =
      (Ξ).hom.app ((L(X)).obj M) ≫ (push(Y)).map ((E(Y)).counitIso.inv.app V) := by
    simp only [siteRestrictionDirectImageIso, siteDirectImageSquareIso, Iso.trans_hom,
      NatTrans.comp_app, Iso.symm_hom, Category.assoc]
    rfl
  rw [hp, Category.assoc] at h
  have he : (classicalLocalHomeomorphRestrictionIso X R U).hom.app M =
      (E(Y)).counitIso.inv.app V ≫ (E(Y)).functor.map e := by
    simp only [classicalLocalHomeomorphRestrictionIso, Iso.trans_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
      Functor.rightUnitor_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id, e, V]
    erw [(E(Y)).functor.map_id, Category.id_comp]
    rfl
  rw [he]
  rw [Functor.map_comp]
  exact h

end Langlands.Cohomology.ArtinComparison
