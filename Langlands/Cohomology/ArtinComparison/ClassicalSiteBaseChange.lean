import Langlands.Cohomology.ArtinComparison.ComplexEtaleSite
import Langlands.Shimura.Coefficients.EtaleTorsorPullback
import Langlands.Topology.LocalHomeomorphRestriction

/-! # Base change of the classical site functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.Coefficients (etaleObjectPullback)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (X Y : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]
  [LocallyOfFiniteType Y.hom] (f : Y ⟶ X)

local notation "F" => schemePointTopCatFunctor ℂ ℂ
set_option hygiene false in
local notation "E" => etaleObjectPullback f.left
set_option hygiene false in
local notation "P" => TopCat.LocalHomeomorphOver.pullbackSiteMap ((F).map f)

private def pbFst (V : X.left.Etale) :
    ((complexEtaleOver Y).obj ((E).obj V)).left ⟶ ((complexEtaleOver X).obj V).left :=
  Over.homMk (pullback.fst V.hom f.left) (by
    change pullback.fst V.hom f.left ≫ (V.hom ≫ X.hom) =
      pullback.snd V.hom f.left ≫ Y.hom
    rw [← Over.w f]
    simp only [← Category.assoc, pullback.condition])

omit [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] in
private theorem pbIsPullback (V : X.left.Etale) :
    IsPullback (pbFst X Y f V) ((complexEtaleOver Y).obj ((E).obj V)).hom
      ((complexEtaleOver X).obj V).hom f := by
  apply IsPullback.of_map_of_faithful (Over.forget (Spec (.of ℂ)))
  exact IsPullback.of_hasPullback V.hom f.left

private theorem classicalPbIsPullback (V : X.left.Etale) :
    IsPullback ((F).map (pbFst X Y f V))
      ((classicalSiteMap Y).obj ((E).obj V)).hom ((classicalSiteMap X).obj V).hom
      ((F).map f) :=
  (pbIsPullback X Y f V).map F

private def baseChangeObjIso (V : X.left.Etale) :
    (classicalSiteMap Y).obj ((E).obj V) ≅ (P).obj ((classicalSiteMap X).obj V) :=
  MorphismProperty.Over.isoMk (classicalPbIsPullback X Y f V).isoPullback
    (classicalPbIsPullback X Y f V).isoPullback_hom_snd

@[reassoc]
private theorem baseChangeObjIso_fst (V : X.left.Etale) :
    (baseChangeObjIso X Y f V).hom.left ≫
      pullback.fst ((classicalSiteMap X).obj V).hom ((F).map f) =
      (F).map (pbFst X Y f V) :=
  (classicalPbIsPullback X Y f V).isoPullback_hom_fst

@[reassoc]
private theorem baseChangeObjIso_snd (V : X.left.Etale) :
    (baseChangeObjIso X Y f V).hom.left ≫
      pullback.snd ((classicalSiteMap X).obj V).hom ((F).map f) =
      ((classicalSiteMap Y).obj ((E).obj V)).hom :=
  (classicalPbIsPullback X Y f V).isoPullback_hom_snd

omit [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] in
private theorem pbFst_naturality {V W : X.left.Etale} (a : V ⟶ W) :
    ((complexEtaleOver Y).map ((E).map a)).left ≫ pbFst X Y f W =
      pbFst X Y f V ≫ ((complexEtaleOver X).map a).left := by
  apply Over.OverMorphism.ext
  change ((E).map a).left ≫ pullback.fst W.hom f.left = pullback.fst V.hom f.left ≫ a.left
  exact pullback.lift_fst _ _ _

/-- The classical site functor commutes with base change along a morphism of complex schemes. -/
def classicalSiteMapBaseChangeIsoOf :
    E ⋙ classicalSiteMap Y ≅ classicalSiteMap X ⋙ P :=
  NatIso.ofComponents (baseChangeObjIso X Y f) (by
    intro V W a
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change (((classicalSiteMap Y).map ((E).map a)).left ≫ (baseChangeObjIso X Y f W).hom.left) ≫
          pullback.fst _ _ = ((baseChangeObjIso X Y f V).hom.left ≫
            ((P).map ((classicalSiteMap X).map a)).left) ≫ pullback.fst _ _
      rw [Category.assoc, baseChangeObjIso_fst, Category.assoc,
        MorphismProperty.Over.pullback_map_left, pullback.lift_fst, baseChangeObjIso_fst_assoc]
      exact ((F).map_comp _ _).symm.trans
        ((congrArg (F).map (pbFst_naturality X Y f a)).trans ((F).map_comp _ _))
    · change (((classicalSiteMap Y).map ((E).map a)).left ≫ (baseChangeObjIso X Y f W).hom.left) ≫
          pullback.snd _ _ = ((baseChangeObjIso X Y f V).hom.left ≫
            ((P).map ((classicalSiteMap X).map a)).left) ≫ pullback.snd _ _
      rw [Category.assoc, baseChangeObjIso_snd, Category.assoc,
        MorphismProperty.Over.pullback_map_left, pullback.lift_snd, baseChangeObjIso_snd]
      exact MorphismProperty.Over.w ((classicalSiteMap Y).map ((E).map a)))

/-- The first projection of the site comparison is the complex point map
of the first scheme projection. -/
theorem classicalSiteMapBaseChangeIsoOf_hom_fst
    (X Y : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : Y ⟶ X) (V : X.left.Etale) :
    ((classicalSiteMapBaseChangeIsoOf X Y f).hom.app V).left ≫
      pullback.fst ((classicalSiteMap X).obj V).hom ((F).map f) =
    (F).map (Over.homMk (pullback.fst V.hom f.left) (by
      change pullback.fst V.hom f.left ≫ (V.hom ≫ X.hom) =
        pullback.snd V.hom f.left ≫ Y.hom
      rw [← Over.w f]
      simp only [← Category.assoc, pullback.condition])) :=
  baseChangeObjIso_fst X Y f V

end Langlands.Cohomology.ArtinComparison
