import Langlands.Cohomology.ArtinComparison.ClassicalSiteBaseChange
import Langlands.Cohomology.ArtinComparison.EtaleObjectRestriction
import Langlands.Geometry.EtaleRestrictionRightAdjoint
import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Adjoint site comparisons along an étale object -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.EtalePullback (siteMap siteMapPullbackAdjunction)
open Langlands.Shimura.Coefficients (etaleObjectPullback)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

local notation "F" => schemePointTopCatFunctor ℂ ℂ

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (U : X.left.Etale)

set_option hygiene false in
local notation "f" => (complexEtaleOver X).obj U |>.hom
set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "A" => (classicalSiteMap X).obj U
set_option hygiene false in
local notation "a" => siteMapPullbackAdjunction U.hom
set_option hygiene false in
local notation "b" => TopCat.LocalHomeomorphOver.postPullbackAdjunction (A).hom (A).prop

private instance : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

set_option maxHeartbeats 600000 in
/-- The site pullback comparison is the adjoint mate of the postcomposition
comparison for an étale object. -/
theorem classicalSiteMapBaseChangeIso_mate :
    mateEquiv (a) (b) (classicalSiteMapPostIso X U).hom =
      (classicalSiteMapBaseChangeIsoOf X Y (f)).hom := by
  let m : etaleObjectPullback U.hom ⋙ classicalSiteMap Y ⟶
      classicalSiteMap X ⋙ TopCat.LocalHomeomorphOver.pullbackSiteMap (A).hom :=
    mateEquiv (a) (b) (classicalSiteMapPostIso X U).hom
  apply NatTrans.ext
  funext V
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · have h := congrArg (fun k => k.left)
      (mateEquiv_counit (G := classicalSiteMap Y) (H := classicalSiteMap X)
        (a) (b) (classicalSiteMapPostIso X U).hom V)
    change (m.app V).left ≫ pullback.fst ((classicalSiteMap X).obj V).hom (A).hom =
      ((classicalSiteMapPostIso X U).hom.app ((etaleObjectPullback U.hom).obj V)).left ≫
        ((classicalSiteMap X).map ((a).counit.app V)).left at h
    refine h.trans (Eq.trans ?_ (classicalSiteMapBaseChangeIsoOf_hom_fst X Y (f) V).symm)
    let c := (complexEtaleOver X).map ((a).counit.app V)
    let j : ((complexEtaleOver X).obj ((siteMap U.hom).obj
        ((etaleObjectPullback U.hom).obj V))).left ⟶
        ((complexEtaleOver Y).obj ((etaleObjectPullback U.hom).obj V)).left :=
      Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ (pullback.snd V.hom U.hom ≫ U.hom ≫ X.hom) =
          (pullback.snd V.hom U.hom ≫ U.hom) ≫ X.hom
        simp only [Category.id_comp, Category.assoc])
    change (F).map j ≫ (F).map c.left = _
    rw [← Functor.map_comp]
    congr 1
  · exact (MorphismProperty.Over.w (m.app V)).trans
      (MorphismProperty.Over.w ((classicalSiteMapBaseChangeIsoOf X Y (f)).hom.app V)).symm

set_option maxHeartbeats 600000 in
/-- Componentwise unit identity for the site adjunction mate. -/
theorem classicalSiteMapBaseChangeIso_unit (V : (Y).left.Etale) :
    (classicalSiteMap Y).map ((a).unit.app V) ≫
        (classicalSiteMapBaseChangeIsoOf X Y (f)).hom.app ((siteMap U.hom).obj V) =
      (b).unit.app ((classicalSiteMap Y).obj V) ≫
        (TopCat.LocalHomeomorphOver.pullbackSiteMap (A).hom).map
          ((classicalSiteMapPostIso X U).hom.app V) := by
  have h := unit_mateEquiv (G := classicalSiteMap Y) (H := classicalSiteMap X)
    (a) (b) (classicalSiteMapPostIso X U).hom V
  rw [classicalSiteMapBaseChangeIso_mate X U] at h
  exact h

end Langlands.Cohomology.ArtinComparison
