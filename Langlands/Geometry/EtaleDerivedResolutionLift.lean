import Langlands.Geometry.EtaleDerivedResolutionComparison
import Langlands.Cohomology.AcyclicResolution.Comparison
import Langlands.Cohomology.AcyclicResolution.Composition

/-! # Geometric cohomology pullback computed by a lift of resolutions -/

noncomputable section

universe u wY wZ wR

namespace Langlands.Geometry.EtaleDerivedGlobalPullback

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open EtaleInverseImage EtaleDerivedSections
open Langlands.Cohomology Langlands.Cohomology.DerivedPlus
open Langlands.Cohomology.DerivedPlusSource

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Extend

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- In a degree coming from the original complex, the inverse of the
extension comparison `mapExtendIso` is the image of the identification of the
extended term. -/
@[reassoc]
lemma mapExtendIso_inv_f_comp_extendXIso_hom (K : HomologicalComplex C c)
    (e : c.Embedding c') {i : ι} {i' : ι'} (hi : e.f i = i') :
    (mapExtendIso F K e).inv.f i' ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom =
      F.map (K.extendXIso e hi).hom := by
  have aux (j : Option ι) (hj : j = some i) :
      (extendXMapIso F K j).inv ≫
        (HomologicalComplex.extend.XIso ((F.mapHomologicalComplex c).obj K) hj).hom =
      F.map (HomologicalComplex.extend.XIso K hj).hom := by
    subst hj
    dsimp [extendXMapIso, HomologicalComplex.extend.XIso, HomologicalComplex.extend.X]
    simp
  exact aux _ (e.r_eq_some hi)

end Extend

section HomologySquare

variable {C : Type*} [Category* C] [Abelian C]
  {D : Type*} [Category* D] [Abelian D]
  {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ E) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- A map of natural-indexed image resolutions, extended by zero and
localized, induces its own homology map under the image-homology
identifications. -/
@[reassoc]
theorem imageHomologyIso_extendMap {X : C} {X' : D} (I : InjectiveResolution X)
    (I' : InjectiveResolution X')
    (Ψ : (F.mapHomologicalComplex _).obj I.cocomplex ⟶
      (G.mapHomologicalComplex _).obj I'.cocomplex) (q : ℕ) :
    (DerivedCategory.Plus.homologyFunctor E q).map
        (DerivedCategory.Plus.Q.map
          (ObjectProperty.homMk (HomologicalComplex.extendMap Ψ ComplexShape.embeddingUpNat) :
            imageResolution F I ⟶ imageResolution G I')) ≫
        (imageHomologyIso G I' q).hom =
      (imageHomologyIso F I q).hom ≫ HomologicalComplex.homologyMap Ψ q := by
  have h := HomologicalComplex.extendHomologyIso_hom_naturality Ψ
    ComplexShape.embeddingUpNat (j := q) (j' := (q : ℤ)) rfl
  simp only [imageHomologyIso, Iso.trans_hom]
  rw [localizedHomologyIso_hom_naturality_assoc]
  simpa only [Category.assoc, ObjectProperty.homMk] using
    congrArg ((localizedHomologyIso (imageResolution F I) q).hom ≫ ·) h

end HomologySquare

variable {Y Z : Scheme.{u}} (g : Z ⟶ Y) (R : Type u) [CommRing R]

section Lift

variable {B : ModuleSheaf Y R} (J : InjectiveResolution B)
  (I' : InjectiveResolution ((inverseImage g R).obj B))
  (lam : ((inverseImage g R).mapHomologicalComplex _).obj J.cocomplex ⟶ I'.cocomplex)

/-- A cochain map from the inverse image of an injective resolution to an
injective resolution of the inverse image, extended by zero to bounded-below
complexes. -/
def resolutionLiftPlus :
    (inverseImage g R).mapCochainComplexPlus.obj (resolutionPlus J) ⟶ resolutionPlus I' :=
  ObjectProperty.homMk
    ((mapExtendIso (inverseImage g R) J.cocomplex ComplexShape.embeddingUpNat).inv ≫
      HomologicalComplex.extendMap lam ComplexShape.embeddingUpNat)

private theorem inverseImageSingleComplexIso_hom' (F : ModuleSheaf Y R) :
    (inverseImageSingleComplexIso g R F).hom.hom =
      ((inverseImage g R).mapCochainComplexSingleFunctor 0).hom.app F := by
  change (CochainComplex.Plus.ι _).map (inverseImageSingleComplexIso g R F).hom = _
  simp only [inverseImageSingleComplexIso, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, Iso.app_hom]

/-- The extended lift carries the inverse image of the augmentation of `J` to
the augmentation of `I'`, when the lift is compatible with the augmentations. -/
theorem resolutionLiftPlus_augmentation
    (hlam : AcyclicResolution.mapResolutionAugmentation (inverseImage g R) J.ι ≫ lam = I'.ι) :
    (inverseImage g R).mapCochainComplexPlus.map
        (ObjectProperty.homMk J.ι' : singlePlus B ⟶ resolutionPlus J) ≫
        resolutionLiftPlus g R J I' lam =
      (inverseImageSingleComplexIso g R B).hom ≫
        (ObjectProperty.homMk I'.ι' : singlePlus _ ⟶ resolutionPlus I') := by
  have h0 := congrArg (fun φ => HomologicalComplex.Hom.f φ 0) hlam
  simp only [HomologicalComplex.comp_f,
    AcyclicResolution.mapResolutionAugmentation_f_zero] at h0
  apply (CochainComplex.Plus.ι _).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  change ((inverseImage g R).mapHomologicalComplex (.up ℤ)).map J.ι' ≫
      ((mapExtendIso (inverseImage g R) J.cocomplex ComplexShape.embeddingUpNat).inv ≫
        HomologicalComplex.extendMap lam ComplexShape.embeddingUpNat) =
    (inverseImageSingleComplexIso g R B).hom.hom ≫ I'.ι'
  rw [inverseImageSingleComplexIso_hom']
  apply (cancel_epi (((inverseImage g R).mapCochainComplexSingleFunctor 0).inv.app B)).mp
  rw [Iso.inv_hom_id_app_assoc]
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, Functor.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, InjectiveResolution.ι'_f_zero,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := 0)
      (i' := (0 : ℤ)) (by simp),
    Functor.map_comp, Category.assoc]
  rw [mapExtendIso_inv_f_comp_extendXIso_hom_assoc]
  dsimp only [InjectiveResolution.cochainComplexXIso]
  rw [← Functor.map_comp_assoc (inverseImage g R) (J.cocomplex.extendXIso _ _).inv,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% h0, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Ordinary section pullback on the resolution `J`, followed by the sections
of the lift `lam`. -/
def resolutionLiftSquare :
    ((sections Y R).mapHomologicalComplex _).obj J.cocomplex ⟶
      ((sections Z R).mapHomologicalComplex _).obj I'.cocomplex :=
  (NatTrans.mapHomologicalComplex (sectionsPullback g R) _).app J.cocomplex ≫
    ((sections Z R).mapHomologicalComplex _).map lam

private theorem imageResolutionComparison_hom_eq
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] {F : C} (I : InjectiveResolution F) :
    (imageResolutionComparison G I).hom.hom =
      (mapExtendIso G I.cocomplex ComplexShape.embeddingUpNat).inv := by
  change (CochainComplex.Plus.ι D).map (imageResolutionComparison G I).hom = _
  simp only [imageResolutionComparison, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, Iso.symm_hom]

/-- On bounded-below complexes, the termwise section pullback on `J` followed by
the sections of the extended lift is the extension of `resolutionLiftSquare`. -/
@[reassoc] theorem sectionsComplexPullback_resolutionLift :
    (sectionsComplexPullback g R).app (resolutionPlus J) ≫
      (sections Z R).mapCochainComplexPlus.map (resolutionLiftPlus g R J I' lam) ≫
      (imageResolutionComparison (sections Z R) I').hom =
    (imageResolutionComparison (sections Y R) J).hom ≫
      (ObjectProperty.homMk (HomologicalComplex.extendMap (resolutionLiftSquare g R J I' lam)
        ComplexShape.embeddingUpNat) :
          imageResolution (sections Y R) J ⟶ imageResolution (sections Z R) I') := by
  have hs :
      ((sectionsComplexPullback g R).app (resolutionPlus J)).hom =
        (NatTrans.mapHomologicalComplex (sectionsPullback g R) (.up ℤ)).app
          J.cochainComplex := by
    apply HomologicalComplex.hom_ext
    intro i
    exact sectionsComplexPullback_app_f g R (resolutionPlus J) i
  have key := extendMapIso_hom_app ComplexShape.embeddingUpNat (sectionsPullback g R)
    J.cocomplex
  dsimp only [extendMapIso, Iso.symm_hom] at key
  rw [mapExtendIso_comp_inv] at key
  have hnat := extendMapIso_hom_naturality ComplexShape.embeddingUpNat (sections Z R) lam
  dsimp only [extendMapIso, Iso.symm_hom] at hnat
  apply (CochainComplex.Plus.ι (ModuleCat.{u} R)).map_injective
  change ((sectionsComplexPullback g R).app (resolutionPlus J)).hom ≫
      ((sections Z R).mapHomologicalComplex (.up ℤ)).map
        ((mapExtendIso (inverseImage g R) J.cocomplex ComplexShape.embeddingUpNat).inv ≫
          HomologicalComplex.extendMap lam ComplexShape.embeddingUpNat) ≫
      (imageResolutionComparison (sections Z R) I').hom.hom =
    (imageResolutionComparison (sections Y R) J).hom.hom ≫
      HomologicalComplex.extendMap (resolutionLiftSquare g R J I' lam)
        ComplexShape.embeddingUpNat
  rw [hs, imageResolutionComparison_hom_eq, imageResolutionComparison_hom_eq]
  change (NatTrans.mapHomologicalComplex (sectionsPullback g R) (.up ℤ)).app
        J.cochainComplex ≫
      ((sections Z R).mapHomologicalComplex (.up ℤ)).map
        ((mapExtendIso (inverseImage g R) J.cocomplex ComplexShape.embeddingUpNat).inv ≫
          HomologicalComplex.extendMap lam ComplexShape.embeddingUpNat) ≫
      (mapExtendIso (sections Z R) I'.cocomplex ComplexShape.embeddingUpNat).inv =
    (mapExtendIso (sections Y R) J.cocomplex ComplexShape.embeddingUpNat).inv ≫
      HomologicalComplex.extendMap (resolutionLiftSquare g R J I' lam)
        ComplexShape.embeddingUpNat
  rw [Functor.map_comp, Category.assoc, hnat, resolutionLiftSquare,
    HomologicalComplex.extendMap_comp]
  exact (reassoc_of% key) _

variable [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
  [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]

/-- Derived inverse image of the singleton-to-resolution isomorphism of `J`,
followed by the localized lift, is the derived singleton comparison followed
by the singleton-to-resolution isomorphism of `I'`. -/
@[reassoc] theorem plusSingleIso_resolutionLift
    (hlam : AcyclicResolution.mapResolutionAugmentation (inverseImage g R) J.ι ≫ lam = I'.ι) :
    (EtaleDerivedInverseImage.plusFunctor g R).map (singleIsoOfResolution J).hom ≫
      (EtaleDerivedInverseImage.plusFactors g R).hom.app (resolutionPlus J) ≫
        DerivedCategory.Plus.Q.map (resolutionLiftPlus g R J I' lam) =
      (EtaleDerivedInverseImage.plusSingleIso g R 0).hom.app B ≫
        (singleIsoOfResolution I').hom := by
  have hn := (EtaleDerivedInverseImage.plusFactors g R).hom.naturality
    (ObjectProperty.homMk J.ι' : singlePlus B ⟶ resolutionPlus J)
  dsimp only [Functor.comp_map] at hn
  rw [singleIsoOfResolution_hom_eq_localized_augmentation,
    singleIsoOfResolution_hom_eq_localized_augmentation, reassoc_of% hn,
    ← Functor.map_comp, resolutionLiftPlus_augmentation g R J I' lam hlam,
    Functor.map_comp, plusSingleIso_hom_eq, Category.assoc]

variable [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- Geometric sheaf-derived pullback, computed with the resolution `J` of `B`
and the resolution `I'` of its inverse image, is the localized extension of
`resolutionLiftSquare`. -/
@[reassoc] theorem sheafDerivedPullback_resolutionLift
    (hlam : AcyclicResolution.mapResolutionAugmentation (inverseImage g R) J.ι ≫ lam = I'.ι) :
    (sheafDerivedPullback g R).app B ≫ (imageResolutionIso (sections Z R) I').hom =
    (imageResolutionIso (sections Y R) J).hom ≫
      DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk (HomologicalComplex.extendMap (resolutionLiftSquare g R J I' lam)
          ComplexShape.embeddingUpNat) :
            imageResolution (sections Y R) J ⟶ imageResolution (sections Z R) I') := by
  have hn := (derivedPullback g R).naturality (singleIsoOfResolution J).hom
  dsimp only [Functor.comp_map, EtaleDerivedSectionsPlus.rightDerivedFunctor] at hn
  have hu := (sections Z R).rightDerivedFunctorPlusUnit.naturality
    (resolutionLiftPlus g R J I' lam)
  dsimp only [Functor.comp_map] at hu
  simp only [sheafDerivedPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, imageResolutionIso, derivedComplexIso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  change (derivedPullback g R).app
      ((DerivedCategory.Plus.singleFunctor (ModuleSheaf Y R) 0).obj B) ≫
      (sections Z R).rightDerivedFunctorPlus.map
        ((EtaleDerivedInverseImage.plusSingleIso g R 0).hom.app B) ≫
      (sections Z R).rightDerivedFunctorPlus.map (singleIsoOfResolution I').hom ≫
      inv ((sections Z R).rightDerivedFunctorPlusUnit.app (resolutionPlus I')) ≫
      DerivedCategory.Plus.Q.map (imageResolutionComparison (sections Z R) I').hom =
    (sections Y R).rightDerivedFunctorPlus.map (singleIsoOfResolution J).hom ≫ _
  rw [← Functor.map_comp_assoc, ← plusSingleIso_resolutionLift g R J I' lam hlam,
    Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% hn]
  refine congrArg
    ((sections Y R).rightDerivedFunctorPlus.map (singleIsoOfResolution J).hom ≫ ·) ?_
  apply (cancel_epi
    ((sections Y R).rightDerivedFunctorPlusUnit.app (resolutionPlus J))).mp
  erw [derivedPullback_normalization_assoc]
  rw [← reassoc_of% hu, IsIso.hom_inv_id_assoc]
  simp only [← Functor.map_comp]
  rw [sectionsComplexPullback_resolutionLift]
  rw [Functor.map_comp]
  simp only [IsIso.hom_inv_id_assoc]

/-- Geometric cohomology pullback on a class represented with an injective
resolution `J` of `B` is the homology of ordinary section pullback on `J`
followed by the comparison map of any augmentation-compatible lift `lam` to an
injective resolution `I'` of the inverse image. -/
theorem cohomologyPullback_resolutionLift
    (hlam : AcyclicResolution.mapResolutionAugmentation (inverseImage g R) J.ι ≫ lam = I'.ι)
    (q : ℕ) :
    (J.isoRightDerivedObj (sections Y R) q).inv ≫ (cohomologyPullback g R q).app B =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (sectionsPullback g R) _).app J.cocomplex) q ≫
        AcyclicResolution.comparison (sections Z R) I' lam q := by
  have hY := imageHomologyIso_comp (sections Y R) J q
  have hZ := imageHomologyIso_comp (sections Z R) I' q
  have hD := sheafDerivedPullback_resolutionLift g R J I' lam hlam
  have hE := imageHomologyIso_extendMap (sections Y R) (sections Z R) J I'
    (resolutionLiftSquare g R J I' lam) q
  have hY' : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) q).map
        (imageResolutionIso (sections Y R) J).hom ≫
        (imageHomologyIso (sections Y R) J q).hom =
      (homologyIso (sections Y R) J q).hom ≫
        (J.isoRightDerivedObj (sections Y R) q).hom := by
    rw [← hY]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hYn : (EtaleDerivedSectionsPlus.homologyNatIso Y R q).inv.app B =
      (homologyIso (sections Y R) J q).inv := by
    rw [← Iso.app_inv]
    congr 1
    exact Iso.ext (EtaleDerivedSectionsPlus.homologyNatIso_hom_app Y R J q)
  simp only [cohomologyPullback, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp]
  rw [hYn, EtaleDerivedSectionsPlus.homologyNatIso_hom_app Z R I' q, ← hZ,
    ← Functor.map_comp_assoc, hD, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hE, reassoc_of% hY', Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  simp only [AcyclicResolution.comparison, resolutionLiftSquare, Functor.comp_map,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp,
    Category.assoc]

end Lift

end Langlands.Geometry.EtaleDerivedGlobalPullback
