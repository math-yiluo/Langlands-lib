import Langlands.Cohomology.DerivedPlusExactSource
import Langlands.Cohomology.DerivedPlusSource
import Langlands.Cohomology.DerivedPlusZero
import Langlands.Cohomology.ExtendMap
import Langlands.Cohomology.DerivedExactComposition
import Langlands.Cohomology.AcyclicResolution.Comparison
import Langlands.Cohomology.AcyclicResolution.Composition
import Langlands.Geometry.EtaleDerivedResolutionLift

/-! # Derived comparisons along an exact source functor, computed by lifts of resolutions -/

noncomputable section

universe uC vC wC uD vD wD uE vE wE

namespace Langlands.Cohomology.DerivedPlusExactSource

open CategoryTheory CategoryTheory.Limits
open DerivedPlus DerivedPlusSource

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true


variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (F : C ⥤ E) [F.Additive] (G : D ⥤ E) [G.Additive] (τ : F ⟶ T ⋙ G)

/-- The composite of termwise applications, as in the definition of `comparisonUnit`. -/
private def compositeIso :
    T.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ (T ⋙ G).mapCochainComplexPlus :=
  NatIso.ofComponents (fun A => (CochainComplex.Plus.ι E).preimageIso
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ G)) (.up ℤ)).app A.obj))
    (fun {_ _} a => by
      apply (CochainComplex.Plus.ι E).map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      exact (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ G)) (.up ℤ)).hom.naturality a.hom)

omit [EnoughInjectives C] in
/-- The comparison unit on a complex representative: the termwise comparison, the right-derived
unit of `G` on the image complex, and the exact derived image of the representative. -/
private theorem comparisonUnit_app' (A : CochainComplex.Plus C) :
    (comparisonUnit T F G τ).app A =
      DerivedCategory.Plus.Q.map
        (show F.mapCochainComplexPlus.obj A ⟶
            G.mapCochainComplexPlus.obj (T.mapCochainComplexPlus.obj A) from
          ObjectProperty.homMk ((NatTrans.mapHomologicalComplex τ _).app A.obj)) ≫
      G.rightDerivedFunctorPlusUnit.app (T.mapCochainComplexPlus.obj A) ≫
      G.rightDerivedFunctorPlus.map ((mapDerivedPlusFactors T).inv.app A) := by
  have h : (comparisonUnit T F G τ).app A =
      DerivedCategory.Plus.Q.map
        (τ.mapCochainComplexPlus.app A ≫ (compositeIso T G).inv.app A) ≫
      G.rightDerivedFunctorPlusUnit.app (T.mapCochainComplexPlus.obj A) ≫
      G.rightDerivedFunctorPlus.map ((mapDerivedPlusFactors T).inv.app A) := by
    simp only [comparisonUnit, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id]
    rfl
  rw [h]
  congr 2
  apply (CochainComplex.Plus.ι E).map_injective
  simp only [Functor.map_comp, compositeIso, NatIso.ofComponents_inv_app,
    Functor.preimageIso_inv, Functor.map_preimage]
  ext n
  simp [Functor.mapHomologicalComplexCompIso]

variable {B : C} (J : InjectiveResolution B) (I' : InjectiveResolution (T.obj B))
  (lam : (T.mapHomologicalComplex _).obj J.cocomplex ⟶ I'.cocomplex)

/-- A cochain map from the image of an injective resolution to an injective resolution of the
image, extended by zero to bounded-below complexes. -/
def resolutionLiftPlus :
    T.mapCochainComplexPlus.obj (resolutionPlus J) ⟶ resolutionPlus I' :=
  ObjectProperty.homMk
    ((mapExtendIso T J.cocomplex ComplexShape.embeddingUpNat).inv ≫
      HomologicalComplex.extendMap lam ComplexShape.embeddingUpNat)

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T] in
/-- The extended lift carries the image of the augmentation of `J` to the augmentation of
`I'`, when the lift is compatible with the augmentations. -/
theorem resolutionLiftPlus_augmentation
    (hlam : AcyclicResolution.mapResolutionAugmentation T J.ι ≫ lam = I'.ι) :
    (T.mapHomologicalComplex _).map J.ι' ≫ (resolutionLiftPlus T J I' lam).hom =
      (T.mapCochainComplexSingleFunctor 0).hom.app B ≫ I'.ι' := by
  have h0 := congrArg (fun φ => HomologicalComplex.Hom.f φ 0) hlam
  simp only [HomologicalComplex.comp_f,
    AcyclicResolution.mapResolutionAugmentation_f_zero] at h0
  apply (cancel_epi ((T.mapCochainComplexSingleFunctor 0).inv.app B)).mp
  rw [Iso.inv_hom_id_app_assoc]
  apply HomologicalComplex.from_single_hom_ext
  simp only [resolutionLiftPlus, ObjectProperty.homMk_hom, HomologicalComplex.comp_f,
    Functor.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, InjectiveResolution.ι'_f_zero,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := 0)
      (i' := (0 : ℤ)) (by simp),
    Functor.map_comp, Category.assoc]
  rw [Langlands.Geometry.EtaleDerivedGlobalPullback.mapExtendIso_inv_f_comp_extendXIso_hom_assoc]
  dsimp only [InjectiveResolution.cochainComplexXIso]
  rw [← Functor.map_comp_assoc T (J.cocomplex.extendXIso _ _).inv,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% h0, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

omit [EnoughInjectives C] [EnoughInjectives D] in
/-- The exact derived image of the singleton-to-resolution isomorphism of `J`, followed by the
representative comparison and the localized lift, is the singleton comparison followed by the
singleton-to-resolution isomorphism of `I'`. -/
@[reassoc]
theorem mapDerivedPlus_singleIsoOfResolution_lift
    (hlam : AcyclicResolution.mapResolutionAugmentation T J.ι ≫ lam = I'.ι) :
    (mapDerivedPlus T).map (singleIsoOfResolution J).hom ≫
        (mapDerivedPlusFactors T).hom.app (resolutionPlus J) ≫
        DerivedCategory.Plus.Q.map (resolutionLiftPlus T J I' lam) =
      (mapDerivedPlusSingleIso T 0).hom.app B ≫ (singleIsoOfResolution I').hom := by
  have hn := (mapDerivedPlusFactors T).hom.naturality
    (ObjectProperty.homMk J.ι' : singlePlus B ⟶ resolutionPlus J)
  dsimp only [Functor.comp_map] at hn
  rw [singleIsoOfResolution_hom_eq_localized_augmentation,
    singleIsoOfResolution_hom_eq_localized_augmentation, reassoc_of% hn,
    ← Functor.map_comp]
  have hc : T.mapCochainComplexPlus.map
        (ObjectProperty.homMk J.ι' : singlePlus B ⟶ resolutionPlus J) ≫
        resolutionLiftPlus T J I' lam =
      (show T.mapCochainComplexPlus.obj (singlePlus B) ⟶ singlePlus (T.obj B) from
        ObjectProperty.homMk ((T.mapCochainComplexSingleFunctor 0).hom.app B)) ≫
        (show singlePlus (T.obj B) ⟶ resolutionPlus I' from ObjectProperty.homMk I'.ι') := by
    apply (CochainComplex.Plus.ι D).map_injective
    simp only [Functor.map_comp]
    exact resolutionLiftPlus_augmentation T J I' lam hlam
  rw [hc, Functor.map_comp, ← Category.assoc]
  congr 1
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp, mapDerivedPlusFactors, mapDerivedPlusSingleIso,
    NatIso.ofComponents_hom_app, Functor.preimageIso_hom, Functor.map_preimage, Iso.app_hom]
  change T.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single C (.up ℤ) 0).obj B) ≫
      DerivedCategory.Q.map ((T.mapCochainComplexSingleFunctor 0).hom.app B) =
    (T.mapDerivedCategorySingleFunctor 0).hom.app B
  rw [← T.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app,
    Iso.hom_inv_id_app_assoc]

/-- The image comparison followed by the lift: the termwise comparison `τ` on `J`, then `G`
applied to `lam`. -/
def resolutionLiftSquare :
    (F.mapHomologicalComplex _).obj J.cocomplex ⟶ (G.mapHomologicalComplex _).obj I'.cocomplex :=
  (NatTrans.mapHomologicalComplex τ _).app J.cocomplex ≫ (G.mapHomologicalComplex _).map lam

/-- The extension by zero of `resolutionLiftSquare`, as a map of bounded-below complexes. -/
def resolutionLiftSquarePlus : imageResolution F J ⟶ imageResolution G I' :=
  ObjectProperty.homMk
    (HomologicalComplex.extendMap (resolutionLiftSquare T F G τ J I' lam) ComplexShape.embeddingUpNat)

private theorem imageResolutionComparison_hom_eq' {C' : Type*} [Category* C'] [Abelian C']
    {D' : Type*} [Category* D'] [Abelian D']
    (H : C' ⥤ D') [H.Additive] {X : C'} (I : InjectiveResolution X) :
    (imageResolutionComparison H I).hom.hom =
      (mapExtendIso H I.cocomplex ComplexShape.embeddingUpNat).inv := by
  change (CochainComplex.Plus.ι D').map (imageResolutionComparison H I).hom = _
  simp only [imageResolutionComparison, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, Iso.symm_hom]

omit [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] in
/-- On bounded-below complexes, the termwise comparison on `J`, followed by `G` of the extended
lift and the extension comparison for `I'`, is the extension of `resolutionLiftSquare`. -/
theorem termwise_resolutionLift :
    (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex τ _).app
        (resolutionPlus J).obj) :
          F.mapCochainComplexPlus.obj (resolutionPlus J) ⟶
            G.mapCochainComplexPlus.obj (T.mapCochainComplexPlus.obj (resolutionPlus J))) ≫
      G.mapCochainComplexPlus.map (resolutionLiftPlus T J I' lam) ≫
      (imageResolutionComparison G I').hom =
    (imageResolutionComparison F J).hom ≫ resolutionLiftSquarePlus T F G τ J I' lam := by
  have key := extendMapIso_hom_app ComplexShape.embeddingUpNat τ J.cocomplex
  dsimp only [extendMapIso, Iso.symm_hom] at key
  rw [mapExtendIso_comp_inv] at key
  have hnat := extendMapIso_hom_naturality ComplexShape.embeddingUpNat G lam
  dsimp only [extendMapIso, Iso.symm_hom] at hnat
  apply (CochainComplex.Plus.ι E).map_injective
  change (NatTrans.mapHomologicalComplex τ (.up ℤ)).app J.cochainComplex ≫
      (G.mapHomologicalComplex (.up ℤ)).map
        ((mapExtendIso T J.cocomplex ComplexShape.embeddingUpNat).inv ≫
          HomologicalComplex.extendMap lam ComplexShape.embeddingUpNat) ≫
      (imageResolutionComparison G I').hom.hom =
    (imageResolutionComparison F J).hom.hom ≫
      HomologicalComplex.extendMap (resolutionLiftSquare T F G τ J I' lam)
        ComplexShape.embeddingUpNat
  rw [imageResolutionComparison_hom_eq', imageResolutionComparison_hom_eq',
    Functor.map_comp, Category.assoc, hnat, resolutionLiftSquare,
    HomologicalComplex.extendMap_comp]
  exact (reassoc_of% key) _

omit [EnoughInjectives D] in
/-- The derived comparison at `B`, computed with the resolution `J` of `B` and the resolution
`I'` of its image, is the localized extension of `resolutionLiftSquare`. -/
@[reassoc]
theorem derivedComplexComparison_resolutionLift
    [EnoughInjectives D]
    (hlam : AcyclicResolution.mapResolutionAugmentation T J.ι ≫ lam = I'.ι) :
    (derivedComplexComparison T F G τ).app B ≫ (imageResolutionIso G I').hom =
      (imageResolutionIso F J).hom ≫
        DerivedCategory.Plus.Q.map (resolutionLiftSquarePlus T F G τ J I' lam) := by
  have hn : F.rightDerivedFunctorPlus.map (singleIsoOfResolution J).hom ≫
      (rightDerivedComparison T F G τ).app (DerivedCategory.Plus.Q.obj (resolutionPlus J)) =
      (rightDerivedComparison T F G τ).app ((DerivedCategory.Plus.singleFunctor C 0).obj B) ≫
        G.rightDerivedFunctorPlus.map ((mapDerivedPlus T).map (singleIsoOfResolution J).hom) :=
    (rightDerivedComparison T F G τ).naturality (singleIsoOfResolution J).hom
  have hu := G.rightDerivedFunctorPlusUnit.naturality (resolutionLiftPlus T J I' lam)
  dsimp only [Functor.comp_map] at hu
  simp only [derivedComplexComparison, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, imageResolutionIso, derivedComplexIso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [← Functor.map_comp_assoc, ← mapDerivedPlus_singleIsoOfResolution_lift T J I' lam hlam,
    Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% hn]
  refine congrArg (F.rightDerivedFunctorPlus.map (singleIsoOfResolution J).hom ≫ ·) ?_
  apply (cancel_epi (F.rightDerivedFunctorPlusUnit.app (resolutionPlus J))).mp
  rw [rightDerivedComparison_fac_assoc, comparisonUnit_app', IsIso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [← G.rightDerivedFunctorPlus.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← reassoc_of% hu, IsIso.hom_inv_id_assoc,
    ← Functor.map_comp, ← Functor.map_comp, termwise_resolutionLift, Functor.map_comp]

omit [HasDerivedCategory D] [EnoughInjectives D] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] in
/-- The inverse of `homologyNatIso` is computed with any injective resolution. -/
private theorem homologyNatIso_inv_app_eq (q : ℕ) :
    (homologyNatIso F q).inv.app B = (homologyIso F J q).inv := by
  rw [← Iso.app_inv]
  congr 1
  exact Iso.ext (homologyNatIso_hom_app F q J)

omit [EnoughInjectives D] in
/-- In each degree, the cohomology of the derived comparison, read through injective
resolutions, is the homology of the termwise comparison on `J` followed by the comparison map
of any augmentation-compatible lift to an injective resolution of the image. -/
theorem homology_derivedComplexComparison_resolutionLift
    [EnoughInjectives D]
    (hlam : AcyclicResolution.mapResolutionAugmentation T J.ι ≫ lam = I'.ι) (q : ℕ) :
    (J.isoRightDerivedObj F q).inv ≫ (homologyNatIso F q).inv.app B ≫
        (DerivedCategory.Plus.homologyFunctor E q).map
          ((derivedComplexComparison T F G τ).app B) ≫
        (homologyNatIso G q).hom.app (T.obj B) =
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app J.cocomplex) q ≫
        AcyclicResolution.comparison G I' lam q := by
  have hY := imageHomologyIso_comp F J q
  have hZ := imageHomologyIso_comp G I' q
  have hD := derivedComplexComparison_resolutionLift T F G τ J I' lam hlam
  have hE : (DerivedCategory.Plus.homologyFunctor E q).map
        (DerivedCategory.Plus.Q.map (resolutionLiftSquarePlus T F G τ J I' lam)) ≫
        (imageHomologyIso G I' q).hom =
      (imageHomologyIso F J q).hom ≫
        HomologicalComplex.homologyMap (resolutionLiftSquare T F G τ J I' lam) q :=
    Langlands.Geometry.EtaleDerivedGlobalPullback.imageHomologyIso_extendMap F G J I'
      (resolutionLiftSquare T F G τ J I' lam) q
  have hY' : (DerivedCategory.Plus.homologyFunctor E q).map (imageResolutionIso F J).hom ≫
        (imageHomologyIso F J q).hom =
      (homologyIso F J q).hom ≫ (J.isoRightDerivedObj F q).hom := by
    rw [← hY]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [homologyNatIso_inv_app_eq F J q, homologyNatIso_hom_app G q I', ← hZ,
    ← Functor.map_comp_assoc, hD, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hE, reassoc_of% hY', Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  simp only [AcyclicResolution.comparison, resolutionLiftSquare, Functor.comp_map,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp,
    Category.assoc]

end Langlands.Cohomology.DerivedPlusExactSource
