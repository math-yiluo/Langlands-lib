import Langlands.Cohomology.ArtinComparison.ClassicalSiteBaseChange
import Langlands.Cohomology.ArtinComparison.EtaleObjectCohomology
import Langlands.Geometry.EtaleDirectImage
import Langlands.Geometry.FormalGroup.DeligneLatticeBaseChange
import Langlands.Topology.LocalHomeomorphInverseImage

/-! # Evaluation of ordinary direct image on étale objects -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.Coefficients (etaleObjectPullback)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (S X : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
  (f : X ⟶ S) (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "E" => etaleObjectPullback f.left
set_option hygiene false in
local notation "p" => ((schemePointTopCatFunctor ℂ ℂ).map f)
set_option hygiene false in
local notation "D" => TopCat.Sheaf.pushforward Mod p

private instance : PreservesFiniteLimits D := by
  have : PreservesLimits D :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction Mod p).rightAdjoint_preservesLimits
  infer_instance

instance ordinaryPushforward_additive : (D).Additive :=
  Functor.additive_of_preserves_binary_products D

instance ordinaryPushforward_preservesInjectiveObjects : (D).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction Mod p)

/-- The classical direct image to the small étale site commutes with ordinary direct image
along the actual complex-point map. -/
def classicalDirectImageCompIso :
    D ⋙ directImage S R ≅
      directImage X R ⋙ Langlands.Geometry.EtaleDirectImage.directImage f.left Mod := by
  have : (classicalSiteMap X).IsContinuous X.left.smallEtaleTopology
      (TopCat.LocalHomeomorphOver.topology (complexPoints X)) := inferInstance
  have : (E).IsContinuous S.left.smallEtaleTopology X.left.smallEtaleTopology :=
    Langlands.Geometry.EtaleDirectImage.objectPullback_isContinuous f.left
  have : (E ⋙ classicalSiteMap X).IsContinuous S.left.smallEtaleTopology
      (TopCat.LocalHomeomorphOver.topology (complexPoints X)) :=
    Functor.isContinuous_comp _ _ _ X.left.smallEtaleTopology _
  let J := S.left.smallEtaleTopology
  let J' := X.left.smallEtaleTopology
  let K := TopCat.LocalHomeomorphOver.topology (complexPoints S)
  let K' := TopCat.LocalHomeomorphOver.topology (complexPoints X)
  let T := TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints S) Mod
  let T' := TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) Mod
  let A := (classicalSiteMap S).sheafPushforwardContinuous Mod J K
  let B := TopCat.LocalHomeomorphOver.sitePushforward p R
  let C := (classicalSiteMap X).sheafPushforwardContinuous Mod J' K'
  let Q := (E).sheafPushforwardContinuous Mod J J'
  let e : B ⋙ A ≅ C ⋙ Q :=
    Functor.sheafPushforwardContinuousComp' (classicalSiteMapBaseChangeIsoOf S X f).symm Mod J K K' ≪≫
      (Functor.sheafPushforwardContinuousComp E (classicalSiteMap X) Mod J J' K').symm
  exact (Functor.associator D T.functor A).symm ≪≫
    Functor.isoWhiskerRight (TopCat.LocalHomeomorphOver.sitePushforwardIsoOrdinary p R).symm A ≪≫
    Functor.associator T'.functor B A ≪≫ Functor.isoWhiskerLeft T'.functor e ≪≫
    (Functor.associator T'.functor C Q).symm

/-- Sections of the ordinary direct image over an étale object of the base
are sections over its algebraic base change. -/
def ordinaryPushforwardSectionsOnEtaleObjectIso (U : S.left.Etale) :
    D ⋙ sectionsOnEtaleObject S R U ≅ sectionsOnEtaleObject X R ((E).obj U) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (classicalDirectImageCompIso S X f R)
      ((sheafSections S.left.smallEtaleTopology Mod).obj (op U)) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- The evaluation isomorphism respects restriction between étale objects of the base. -/
@[reassoc]
theorem ordinaryPushforwardSectionsOnEtaleObjectIso_spatial {U V : S.left.Etale} (a : V ⟶ U) :
    Functor.whiskerLeft D (sectionsOnEtaleObjectMap S R a) ≫
        (ordinaryPushforwardSectionsOnEtaleObjectIso S X f R V).hom =
      (ordinaryPushforwardSectionsOnEtaleObjectIso S X f R U).hom ≫
        sectionsOnEtaleObjectMap X R ((E).map a) := by
  apply NatTrans.ext
  funext F
  exact ((classicalDirectImageCompIso S X f R).hom.app F).hom.naturality a.op

/-- The ordinary direct image applied to the chosen injective resolution of `F`. -/
def ordinaryDirectImageResolution (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) :
    CochainComplex (TopologicalDerivedSections.ModuleSheaf (complexPoints S) R) ℕ :=
  ((D).mapHomologicalComplex _).obj (injectiveResolution F).cocomplex

omit [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom] in
/-- The direct-imaged resolution has injective terms. -/
theorem ordinaryDirectImageResolution_injective
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (n : ℕ) :
    Injective ((ordinaryDirectImageResolution S X f R F).X n) :=
  (D).injective_obj_of_injective inferInstance

/-- Evaluating a direct-imaged resolution over an étale object computes
ordinary cohomology on the complex points of the algebraic base change. -/
def ordinaryDirectImageResolutionEvaluationIso
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (q : ℕ) (U : S.left.Etale) :
    (((sectionsOnEtaleObject S R U).mapHomologicalComplex _).obj
      (ordinaryDirectImageResolution S X f R F)).homology q ≅
        ((sectionsOnEtaleObject X R ((E).obj U)).rightDerived q).obj F :=
  let I := injectiveResolution F
  (HomologicalComplex.homologyFunctor Mod _ q).mapIso
    ((Functor.mapHomologicalComplexCompIso (ordinaryPushforwardSectionsOnEtaleObjectIso S X f R U)
      (ComplexShape.up ℕ)).app I.cocomplex) ≪≫
    (I.isoRightDerivedObj (sectionsOnEtaleObject X R ((E).obj U)) q).symm

set_option maxHeartbeats 1600000 in
/-- On a direct-imaged resolution the evaluation isomorphism respects the
spatial restriction maps. -/
@[reassoc]
theorem ordinaryDirectImageResolutionEvaluationIso_spatial
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (q : ℕ)
    {U V : S.left.Etale} (a : V ⟶ U) :
    HomologicalComplex.homologyMap
        (((sectionsOnEtaleObjectMap S R a).mapHomologicalComplex (ComplexShape.up ℕ)).app
          (ordinaryDirectImageResolution S X f R F)) q ≫
        (ordinaryDirectImageResolutionEvaluationIso S X f R F q V).hom =
      (ordinaryDirectImageResolutionEvaluationIso S X f R F q U).hom ≫
        (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R ((E).map a)) q).app F := by
  let I := injectiveResolution F
  let K := ordinaryDirectImageResolution S X f R F
  let c := ComplexShape.up ℕ
  let e (U : S.left.Etale) := (Functor.mapHomologicalComplexCompIso
    (ordinaryPushforwardSectionsOnEtaleObjectIso S X f R U) c).app I.cocomplex
  let α := ((sectionsOnEtaleObjectMap S R a).mapHomologicalComplex c).app K
  let β := ((sectionsOnEtaleObjectMap X R ((E).map a)).mapHomologicalComplex c).app I.cocomplex
  have h : α ≫ (e V).hom = (e U).hom ≫ β := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    exact congr_app (ordinaryPushforwardSectionsOnEtaleObjectIso_spatial S X f R a) (I.cocomplex.X n)
  have hh : HomologicalComplex.homologyMap α q ≫ HomologicalComplex.homologyMap (e V).hom q =
      HomologicalComplex.homologyMap (e U).hom q ≫ HomologicalComplex.homologyMap β q := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]
  rw [InjectiveResolution.rightDerived_app_eq (sectionsOnEtaleObjectMap X R ((E).map a))
    (injectiveResolution F) q]
  simp only [ordinaryDirectImageResolutionEvaluationIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, HomologicalComplex.homologyFunctor_map, Category.assoc, Iso.inv_hom_id_assoc]
  exact (reassoc_of% hh) _

end Langlands.Cohomology.ArtinComparison
