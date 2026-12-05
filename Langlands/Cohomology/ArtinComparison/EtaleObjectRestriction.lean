import Langlands.Cohomology.ArtinComparison.EtaleObjectCohomology
import Langlands.Cohomology.DerivedComparisonNaturality
import Langlands.Geometry.EtalePullback

/-! # Restriction and evaluation on étale objects in the classical site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.EtalePullback (siteMap)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (U : X.left.Etale)

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "E" => siteMap U.hom
set_option hygiene false in
local notation "A" => (classicalSiteMap X).obj U
set_option hygiene false in
local notation "L" => TopCat.LocalHomeomorphOver.post (A).hom (A).prop
local notation "P" => schemePointTopCatFunctor ℂ ℂ

private instance : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

private def postSchemeObjIso (V : (Y).left.Etale) :
    ((complexEtaleOver X).obj ((E).obj V)).left ≅ ((complexEtaleOver Y).obj V).left :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 V.left ≫ (V.hom ≫ U.hom ≫ X.hom) = (V.hom ≫ U.hom) ≫ X.hom
    simp only [Category.id_comp, Category.assoc])

private def postObjIso (V : (Y).left.Etale) :
    (classicalSiteMap X).obj ((E).obj V) ≅ (L).obj ((classicalSiteMap Y).obj V) :=
  MorphismProperty.Over.isoMk ((P).mapIso (postSchemeObjIso X U V)) (by
    change (P).map (postSchemeObjIso X U V).hom ≫
        ((P).map ((complexEtaleOver Y).obj V).hom ≫ (P).map ((complexEtaleOver X).obj U).hom) =
      (P).map ((complexEtaleOver X).obj ((E).obj V)).hom
    rw [← (P).map_comp_assoc, ← (P).map_comp]
    congr 1)

/-- Analytification respects postcomposition with the structure map of an étale object. -/
def classicalSiteMapPostIso : E ⋙ classicalSiteMap X ≅ classicalSiteMap Y ⋙ L :=
  NatIso.ofComponents (postObjIso X U) (by
    intro V W f
    apply MorphismProperty.Over.Hom.ext
    change (P).map ((complexEtaleOver X).map ((E).map f)).left ≫
        (P).map (postSchemeObjIso X U W).hom =
      (P).map (postSchemeObjIso X U V).hom ≫
        (P).map ((complexEtaleOver Y).map f).left
    rw [← (P).map_comp, ← (P).map_comp]
    congr 1)

variable (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R

/-- Classical direct image commutes with restriction by postcomposition. -/
def siteRestrictionDirectImageIso :
    directImage X R ⋙ Langlands.Geometry.EtalePullback.restriction U.hom Mod ≅
      restrictToEtaleObject X R U ⋙ directImage Y R := by
  let J := X.left.smallEtaleTopology
  let J' := (Y).left.smallEtaleTopology
  let K := TopCat.LocalHomeomorphOver.topology (complexPoints X)
  let K' := TopCat.LocalHomeomorphOver.topology (complexPoints Y)
  let T := TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) Mod
  let T' := TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints Y) Mod
  have : (classicalSiteMap X).IsContinuous J K := inferInstanceAs
    ((classicalSiteMap X).IsContinuous X.left.smallEtaleTopology
      (TopCat.LocalHomeomorphOver.topology (complexPoints X)))
  have : (classicalSiteMap Y).IsContinuous J' K' := inferInstanceAs
    ((classicalSiteMap Y).IsContinuous (Y).left.smallEtaleTopology
      (TopCat.LocalHomeomorphOver.topology (complexPoints Y)))
  have : (L).IsContinuous K' K := TopCat.LocalHomeomorphOver.post_isContinuous (A).hom (A).prop
  have : (E).IsContinuous J' J := Langlands.Geometry.EtalePullback.siteMap_isContinuous U.hom
  have : (classicalSiteMap Y ⋙ L).IsContinuous J' K :=
    Functor.isContinuous_comp (classicalSiteMap Y) (L) J' K' K
  let F := (classicalSiteMap X).sheafPushforwardContinuous Mod J K
  let G := (L).sheafPushforwardContinuous Mod K' K
  let F' := (classicalSiteMap Y).sheafPushforwardContinuous Mod J' K'
  let G' := (E).sheafPushforwardContinuous Mod J' J
  let e : F ⋙ G' ≅ G ⋙ F' :=
    Functor.sheafPushforwardContinuousComp' (classicalSiteMapPostIso X U) Mod J' J K ≪≫
      (Functor.sheafPushforwardContinuousComp (classicalSiteMap Y) L Mod J' K' K).symm
  change T.functor ⋙ F ⋙ G' ≅ T.functor ⋙ G ⋙ (T'.inverse ⋙ T'.functor) ⋙ F'
  exact Functor.isoWhiskerLeft T.functor (e ≪≫
    Functor.isoWhiskerLeft G
      (Functor.leftUnitor F').symm ≪≫
    Functor.isoWhiskerLeft G (Functor.isoWhiskerRight T'.counitIso.symm F'))

private instance : (restrictToEtaleObject X R U).Additive :=
  inferInstanceAs (TopCat.LocalHomeomorphOver.restriction (A).hom (A).prop R).Additive

private instance : (restrictToEtaleObject X R U).PreservesHomology :=
  inferInstanceAs (TopCat.LocalHomeomorphOver.restriction (A).hom (A).prop R).PreservesHomology

private instance : (restrictToEtaleObject X R U).PreservesInjectiveObjects :=
  inferInstanceAs (TopCat.LocalHomeomorphOver.restriction (A).hom (A).prop R).PreservesInjectiveObjects

private instance (V : (Y).left.Etale) :
    @Functor.Additive (TopologicalDerivedSections.ModuleSheaf (A).left R) Mod _ _ _ _
      (sectionsOnEtaleObject Y R V) :=
  inferInstanceAs (sectionsOnEtaleObject Y R V).Additive

/-- Evaluation over an étale object above `U` agrees with evaluation on the
restricted classical sheaf on the complex points of `U`. -/
def sectionsOnEtaleObjectRestrictionIso (V : (Y).left.Etale) :
    sectionsOnEtaleObject X R ((E).obj V) ≅
      restrictToEtaleObject X R U ⋙ sectionsOnEtaleObject Y R V :=
  Functor.isoWhiskerRight (siteRestrictionDirectImageIso X U R)
    ((sheafSections (Y).left.smallEtaleTopology Mod).obj (op V))

private theorem sectionsOnEtaleObjectRestrictionIso_spatial {V W : (Y).left.Etale} (a : V ⟶ W) :
    sectionsOnEtaleObjectMap X R ((E).map a) ≫
        (sectionsOnEtaleObjectRestrictionIso X U R V).hom =
      (sectionsOnEtaleObjectRestrictionIso X U R W).hom ≫
        Functor.whiskerLeft (restrictToEtaleObject X R U) (sectionsOnEtaleObjectMap Y R a) := by
  apply NatTrans.ext
  funext F
  exact ((siteRestrictionDirectImageIso X U R).hom.app F).hom.naturality a.op

/-- Derived section evaluations over `U` are computed after restriction of the
classical sheaf to its complex point space. -/
def higherSectionsOnEtaleObjectRestrictionIso (V : (Y).left.Etale) (q : ℕ) :
    (sectionsOnEtaleObject X R ((E).obj V)).rightDerived q ≅
      restrictToEtaleObject X R U ⋙ (sectionsOnEtaleObject Y R V).rightDerived q :=
  (Functor.rightUnitor _).symm ≪≫
    DerivedComparison.rightDerivedCompIso (sectionsOnEtaleObject X R ((E).obj V)) (𝟭 _)
      (restrictToEtaleObject X R U) (sectionsOnEtaleObject Y R V)
      (Functor.rightUnitor _ ≪≫ sectionsOnEtaleObjectRestrictionIso X U R V) q

/-- The derived evaluation comparisons preserve the spatial restriction maps. -/
theorem higherSectionsOnEtaleObjectRestrictionIso_spatial
    {V W : (Y).left.Etale} (a : V ⟶ W) (q : ℕ) :
    NatTrans.rightDerived (sectionsOnEtaleObjectMap X R ((E).map a)) q ≫
        (higherSectionsOnEtaleObjectRestrictionIso X U R V q).hom =
      (higherSectionsOnEtaleObjectRestrictionIso X U R W q).hom ≫
        Functor.whiskerLeft (restrictToEtaleObject X R U)
          (NatTrans.rightDerived (sectionsOnEtaleObjectMap Y R a) q) := by
  apply NatTrans.ext
  funext F
  simpa only [higherSectionsOnEtaleObjectRestrictionIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Functor.id_map, Functor.id_obj, Category.id_comp,
    Category.comp_id] using
    DerivedComparison.rightDerivedCompIso_hom_commutes (𝟭 Mod) (restrictToEtaleObject X R U)
      (Functor.rightUnitor _ ≪≫ sectionsOnEtaleObjectRestrictionIso X U R W)
      (Functor.rightUnitor _ ≪≫ sectionsOnEtaleObjectRestrictionIso X U R V)
      (sectionsOnEtaleObjectMap X R ((E).map a)) (sectionsOnEtaleObjectMap Y R a)
      (fun G => by
        have h := congr_app (sectionsOnEtaleObjectRestrictionIso_spatial X U R a) G
        simp only [Iso.trans_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
          Functor.id_map, Functor.id_obj, Functor.whiskerLeft_app] at h ⊢
        exact h) q F

end Langlands.Cohomology.ArtinComparison
