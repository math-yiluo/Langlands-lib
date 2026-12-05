import Langlands.Cohomology.ArtinComparison.ClassicalSiteBaseChange
import Langlands.Cohomology.ArtinComparison.EtaleObjectCohomology
import Langlands.Geometry.EtaleInverseImageRestriction

/-! # Classical inverse image commutes with étale restriction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.Coefficients (etaleObjectPullback)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (U : X.left.Etale)

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "E" => etaleObjectPullback U.hom
set_option hygiene false in
local notation "P" => TopCat.LocalHomeomorphOver.pullbackSiteMap
  ((classicalSiteMap X).obj U).hom

private instance : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

/-- The classical site functor commutes with base change along an étale object. -/
abbrev classicalSiteMapBaseChangeIso : E ⋙ classicalSiteMap Y ≅ classicalSiteMap X ⋙ P :=
  classicalSiteMapBaseChangeIsoOf X Y ((complexEtaleOver X).obj U).hom

variable (R : Type) [CommRing R]

/-- Base change for classical direct image along an étale object. -/
def directImageBaseChangeIso :
    TopCat.LocalHomeomorphOver.pushforward ((classicalSiteMap X).obj U).hom
        ((classicalSiteMap X).obj U).prop R ⋙ directImage X R ≅
      directImage Y R ⋙ Langlands.Geometry.EtaleDirectImage.directImage U.hom (ModuleCat.{0} R) := by
  have hX : (classicalSiteMap X).IsContinuous X.left.smallEtaleTopology
      (TopCat.LocalHomeomorphOver.topology (complexPoints X)) := inferInstance
  have hY : (classicalSiteMap Y).IsContinuous (Y).left.smallEtaleTopology
      (TopCat.LocalHomeomorphOver.topology (complexPoints Y)) := inferInstance
  have : (P).IsContinuous (TopCat.LocalHomeomorphOver.topology (complexPoints X))
      (TopCat.LocalHomeomorphOver.topology (complexPoints Y)) :=
    TopCat.LocalHomeomorphOver.pullbackSiteMap_isContinuous
      ((classicalSiteMap X).obj U).hom ((classicalSiteMap X).obj U).prop
  have : (E).IsContinuous X.left.smallEtaleTopology (Y).left.smallEtaleTopology :=
    Langlands.Geometry.EtaleDirectImage.objectPullback_isContinuous U.hom
  have : (E ⋙ classicalSiteMap Y).IsContinuous X.left.smallEtaleTopology
      (TopCat.LocalHomeomorphOver.topology (complexPoints Y)) :=
    Functor.isContinuous_comp _ _ _ (Y).left.smallEtaleTopology _
  let T := TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) (ModuleCat.{0} R)
  let T' := TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints Y) (ModuleCat.{0} R)
  let A := (classicalSiteMap X).sheafPushforwardContinuous (ModuleCat.{0} R)
    X.left.smallEtaleTopology (TopCat.LocalHomeomorphOver.topology (complexPoints X))
  let B := (P).sheafPushforwardContinuous (ModuleCat.{0} R)
    (TopCat.LocalHomeomorphOver.topology (complexPoints X))
    (TopCat.LocalHomeomorphOver.topology (complexPoints Y))
  let C := (classicalSiteMap Y).sheafPushforwardContinuous (ModuleCat.{0} R)
    (Y).left.smallEtaleTopology (TopCat.LocalHomeomorphOver.topology (complexPoints Y))
  let D := (E).sheafPushforwardContinuous (ModuleCat.{0} R)
    X.left.smallEtaleTopology (Y).left.smallEtaleTopology
  let e : B ⋙ A ≅ C ⋙ D :=
    Functor.sheafPushforwardContinuousComp' (classicalSiteMapBaseChangeIso X U).symm
        (ModuleCat.{0} R) X.left.smallEtaleTopology
        (TopCat.LocalHomeomorphOver.topology (complexPoints X))
        (TopCat.LocalHomeomorphOver.topology (complexPoints Y)) ≪≫
      (Functor.sheafPushforwardContinuousComp E (classicalSiteMap Y) (ModuleCat.{0} R)
        X.left.smallEtaleTopology (Y).left.smallEtaleTopology
        (TopCat.LocalHomeomorphOver.topology (complexPoints Y))).symm
  exact Functor.isoWhiskerLeft T'.functor
    (Functor.isoWhiskerLeft B (Functor.isoWhiskerRight T.counitIso A ≪≫ Functor.leftUnitor A) ≪≫ e)

/-- Analytification of étale module coefficients commutes with restriction to an étale object. -/
def inverseImageRestrictionIso :
    inverseImage X R ⋙ restrictToEtaleObject X R U ≅
      Langlands.Geometry.EtalePullback.restriction U.hom (ModuleCat.{0} R) ⋙ inverseImage Y R :=
  Adjunction.leftAdjointUniq
    (Adjunction.ofNatIsoRight
      ((adjunction X R).comp (TopCat.LocalHomeomorphOver.restrictionPushforwardAdjunction
        ((classicalSiteMap X).obj U).hom ((classicalSiteMap X).obj U).prop R))
      (directImageBaseChangeIso X U R))
    ((Langlands.Geometry.EtaleInverseImage.restrictionGeometricAdjunction U.hom
      (ModuleCat.{0} R)).comp (adjunction Y R))

/-- Analytification preserves constant module sheaves. -/
def inverseImageConstantSheafIso :
    constantSheaf X.left.smallEtaleTopology (ModuleCat.{0} R) ⋙ inverseImage X R ≅
      constantSheaf (Opens.grothendieckTopology (complexPoints X)) (ModuleCat.{0} R) :=
  Adjunction.leftAdjointUniq
    (Adjunction.ofNatIsoRight
      ((constantSheafΓAdj X.left.smallEtaleTopology (ModuleCat.{0} R)).comp (adjunction X R))
      (directImageSectionsIso X R))
    (constantSheafAdj (Opens.grothendieckTopology (complexPoints X)) (ModuleCat.{0} R)
      (isTerminalTop (α := Opens (complexPoints X))))

end Langlands.Cohomology.ArtinComparison
