import Langlands.Geometry.EtaleGeometricCoefficientPullback
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.AbsoluteFrobenius

/-!
# Absolute Frobenius on small étale cohomology

The relative Frobenius of each étale test scheme identifies the inverse image
along absolute Frobenius with the identity. With that coefficient comparison,
absolute Frobenius induces the identity on cohomology.
-/

noncomputable section

universe u wX wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Shimura.Coefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.EtaleAbsoluteFrobenius

open EtaleDirectImage EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open EtaleDerivedInverseImage

variable {X : Scheme.{u}} {p : ℕ} (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0) (m : ℕ)
  (R : Type u) [CommRing R]

local notation "f" => Scheme.iterateFrobenius X hp hX m

private def directImageFrobeniusToIdentity :
    directImage f (ModuleCat.{u} R) ≅ directImage (𝟙 X) (ModuleCat.{u} R) := by
  let e : etaleObjectPullback f ≅ etaleObjectPullback (𝟙 X) :=
    (Etale.overPullbackIterateFrobeniusIso hp hX m).symm
  exact Functor.sheafPushforwardContinuousIso e (ModuleCat.{u} R)
    X.smallEtaleTopology X.smallEtaleTopology

private def directImageFrobeniusIso : directImage f (ModuleCat.{u} R) ≅ 𝟭 (ModuleSheaf X R) :=
  directImageFrobeniusToIdentity hp hX m R ≪≫ directImageId (ModuleCat.{u} R) X

/-- The canonical absolute Frobenius identification on the small étale site. -/
def inverseImageFrobeniusIso : inverseImage f R ≅ 𝟭 (ModuleSheaf X R) :=
  (conjugateIsoEquiv Adjunction.id (inverseImageAdjunction f R)).symm
    (directImageFrobeniusIso hp hX m R).symm

private theorem terminalSectionsFrobenius (G : ModuleSheaf X R) :
    (EtaleDerivedDirectImage.terminalSectionsIso f R).hom.app G =
      ((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op (⊤_ X.Etale))).map
        ((directImageFrobeniusToIdentity hp hX m R).hom.app G) ≫
      (EtaleDerivedDirectImage.terminalSectionsIso (𝟙 X) R).hom.app G := by
  change G.obj.map _ = G.obj.map _ ≫ G.obj.map _
  rw [← G.obj.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  exact (isLimitOfHasTerminalOfPreservesLimit (etaleObjectPullback f)).hom_ext _ _

private theorem directImageSectionsFrobenius (G : ModuleSheaf X R) :
    (EtaleDerivedDirectImage.directImageSectionsIso f R).hom.app G =
      (sections X R).map ((directImageFrobeniusIso hp hX m R).hom.app G) := by
  let β := (directImageFrobeniusToIdentity hp hX m R).hom.app G
  have h : (EtaleDerivedDirectImage.directImageSectionsIso f R).hom.app G =
      (sections X R).map β ≫ (EtaleDerivedDirectImage.directImageSectionsIso (𝟙 X) R).hom.app G := by
    apply (cancel_mono ((sectionsIso X R).hom.app G)).mp
    simp only [EtaleDerivedDirectImage.directImageSectionsIso, Iso.trans_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, NatTrans.comp_app,
      Iso.symm_hom, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [terminalSectionsFrobenius, ← ((sectionsIso X R).hom.naturality_assoc β)]
  rw [h, directImageSectionsIso_id, ← Functor.map_comp]
  rfl

/-- Absolute Frobenius with its canonical coefficient comparison acts as the identity on sections. -/
theorem sectionsPullbackWithCoefficients_frobenius (G : ModuleSheaf X R) :
    sectionsPullbackWithCoefficients f R ((inverseImageFrobeniusIso hp hX m R).hom.app G) = 𝟙 _ := by
  let α := (inverseImageFrobeniusIso hp hX m R).hom.app G
  have hunit : (inverseImageAdjunction f R).unit.app G ≫ (directImage f (ModuleCat.{u} R)).map α =
      (directImageFrobeniusIso hp hX m R).inv.app G := by
    simpa only [Adjunction.id_unit, NatTrans.id_app, Category.id_comp, inverseImageFrobeniusIso,
      conjugateIsoEquiv_symm_apply_hom, Iso.symm_hom, α, Functor.id_obj] using
        (unit_conjugateEquiv_symm Adjunction.id (inverseImageAdjunction f R)
          (directImageFrobeniusIso hp hX m R).inv G).symm
  have hsec := (EtaleDerivedDirectImage.directImageSectionsIso f R).hom.naturality α
  dsimp only [Functor.comp_map] at hsec
  simp only [sectionsPullbackWithCoefficients, sectionsPullback, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, Category.assoc]
  change _ ≫ (EtaleDerivedDirectImage.directImageSectionsIso f R).hom.app _ ≫
    (sections X R).map α = _
  rw [← hsec, ← Functor.map_comp_assoc, hunit, directImageSectionsFrobenius,
    ← Functor.map_comp]
  change (sections X R).map ((directImageFrobeniusIso hp hX m R).inv.app G ≫
    (directImageFrobeniusIso hp hX m R).hom.app G) = 𝟙 _
  rw [Iso.inv_hom_id_app]
  exact (sections X R).map_id G

private def complexComparison (K : CochainComplex.Plus (ModuleSheaf X R)) :
    (inverseImage f R).mapCochainComplexPlus.obj K ⟶ K :=
  (inverseImageFrobeniusIso hp hX m R).hom.mapCochainComplexPlus.app K

private theorem sectionsComplexFrobenius (K : CochainComplex.Plus (ModuleSheaf X R)) :
    (sectionsComplexPullback f R).app K ≫
      (sections X R).mapCochainComplexPlus.map (complexComparison hp hX m R K) = 𝟙 _ := by
  apply (CochainComplex.Plus.ι (ModuleCat.{u} R)).map_injective
  apply HomologicalComplex.hom_ext
  intro i
  change ((sectionsComplexPullback f R).app K).hom.f i ≫
    (sections X R).map ((inverseImageFrobeniusIso hp hX m R).hom.app (K.obj.X i)) = 𝟙 _
  rw [sectionsComplexPullback_app_f]
  exact sectionsPullbackWithCoefficients_frobenius hp hX m R (K.obj.X i)

variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]

private def derivedComparison :
    functor f R ⟶ 𝟭 (DerivedCategory (ModuleSheaf X R)) :=
  (inverseImageFrobeniusIso hp hX m R).hom.mapDerivedCategory ≫
    (Functor.mapDerivedCategoryIdIso (ModuleSheaf X R)).hom

private def plusComparison :
    plusFunctor f R ⟶ 𝟭 (DerivedCategory.Plus (ModuleSheaf X R)) where
  app K := DerivedCategory.Plus.ι.preimage ((derivedComparison hp hX m R).app K.obj)
  naturality {K L} a := by
    apply (DerivedCategory.Plus.ι (C := ModuleSheaf X R)).map_injective
    simp only [Functor.map_comp, Functor.map_preimage]
    exact (derivedComparison hp hX m R).naturality a.hom

private theorem plusComparison_app_Q (K : CochainComplex.Plus (ModuleSheaf X R)) :
    (plusComparison hp hX m R).app (DerivedCategory.Plus.Q.obj K) =
      (plusFactors f R).hom.app K ≫
        DerivedCategory.Plus.Q.map (complexComparison hp hX m R K) := by
  apply (DerivedCategory.Plus.ι (C := ModuleSheaf X R)).map_injective
  simp only [plusComparison, Functor.map_preimage, Functor.map_comp, plusFactors,
    NatIso.ofComponents_hom_app, Iso.app_hom, Functor.preimageIso_hom]
  change (derivedComparison hp hX m R).app (DerivedCategory.Q.obj K.obj) =
    (factors f R).hom.app K.obj ≫ DerivedCategory.Q.map (complexComparison hp hX m R K).hom
  simp only [derivedComparison, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj,
    Functor.mapDerivedCategoryIdIso_hom_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  simp only [complexComparison, factors, NatTrans.mapCochainComplexPlus_app_hom]
  change _ ≫ _ ≫ DerivedCategory.Q.map (𝟙 K.obj) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem plusComparison_app_single (G : ModuleSheaf X R) :
    (plusComparison hp hX m R).app
      ((DerivedCategory.Plus.singleFunctor (ModuleSheaf X R) 0).obj G) =
      (plusSingleIso f R 0).hom.app G ≫
        (DerivedCategory.Plus.singleFunctor (ModuleSheaf X R) 0).map
          ((inverseImageFrobeniusIso hp hX m R).hom.app G) := by
  apply (DerivedCategory.Plus.ι (C := ModuleSheaf X R)).map_injective
  simp only [plusComparison, Functor.map_preimage, Functor.map_comp, plusSingleIso,
    NatIso.ofComponents_hom_app, Iso.app_hom, Functor.preimageIso_hom]
  change (derivedComparison hp hX m R).app
      ((DerivedCategory.singleFunctor (ModuleSheaf X R) 0).obj G) =
      (singleIso f R 0).hom.app G ≫
        (DerivedCategory.singleFunctor (ModuleSheaf X R) 0).map
          ((inverseImageFrobeniusIso hp hX m R).hom.app G)
  simp only [derivedComparison, NatTrans.comp_app,
    NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj, Category.assoc,
    Iso.inv_hom_id_app, singleIso]
  change _ ≫ _ ≫ 𝟙 ((DerivedCategory.singleFunctor (ModuleSheaf X R) 0).obj G) = _
  rw [Category.comp_id]

variable [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

private theorem derivedFrobenius_eq :
    derivedPullback f R ≫
        Functor.whiskerRight (plusComparison hp hX m R)
          (EtaleDerivedSectionsPlus.rightDerivedFunctor X R) ≫
        (EtaleDerivedSectionsPlus.rightDerivedFunctor X R).leftUnitor.hom = 𝟙 _ := by
  apply Functor.rightDerived_ext (sections X R).rightDerivedFunctorPlus
    (sections X R).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso (ModuleSheaf X R))
  apply NatTrans.ext
  funext K
  change (sections X R).rightDerivedFunctorPlusUnit.app K ≫
      (derivedPullback f R).app (DerivedCategory.Plus.Q.obj K) ≫
      (sections X R).rightDerivedFunctorPlus.map
        ((plusComparison hp hX m R).app (DerivedCategory.Plus.Q.obj K)) ≫ 𝟙 _ =
    (sections X R).rightDerivedFunctorPlusUnit.app K ≫ 𝟙 _
  rw [plusComparison_app_Q, Functor.map_comp]
  simp only [Category.comp_id]
  have hn := derivedPullback_normalization f R K
  dsimp only [EtaleDerivedSectionsPlus.rightDerivedFunctor] at hn
  rw [reassoc_of% hn]
  erw [← (sections X R).rightDerivedFunctorPlusUnit.naturality]
  dsimp only [Functor.comp_map, Functor.id_obj]
  rw [← Functor.map_comp_assoc, sectionsComplexFrobenius]
  simp

/-- The absolute Frobenius comparison acts as the identity on derived sections. -/
theorem sheafDerivedPullbackWithCoefficients_frobenius (G : ModuleSheaf X R) :
    sheafDerivedPullbackWithCoefficients f R
      ((inverseImageFrobeniusIso hp hX m R).hom.app G) = 𝟙 _ := by
  exact FunctorPullbackComparison.restrictPullback_id
    (S := DerivedCategory.Plus.singleFunctor (ModuleSheaf X R) 0)
    (P := EtaleDerivedSectionsPlus.rightDerivedFunctor X R)
    (derivedPullback f R) (plusSingleIso f R 0).hom
    (inverseImageFrobeniusIso hp hX m R).hom (plusComparison hp hX m R) G
    (plusComparison_app_single hp hX m R G)
    (by simpa using congr_app (derivedFrobenius_eq hp hX m R) _)

/-- The absolute Frobenius comparison acts as the identity on étale cohomology. -/
theorem cohomologyPullbackWithCoefficients_frobenius (q : ℕ) (G : ModuleSheaf X R) :
    cohomologyPullbackWithCoefficients f R q
      ((inverseImageFrobeniusIso hp hX m R).hom.app G) = 𝟙 _ := by
  have h := sheafDerivedPullbackWithCoefficients_homology f R q
    ((inverseImageFrobeniusIso hp hX m R).hom.app G)
  rw [sheafDerivedPullbackWithCoefficients_frobenius,
    CategoryTheory.Functor.map_id, Category.id_comp] at h
  apply (cancel_epi ((EtaleDerivedSectionsPlus.homologyNatIso X R q).hom.app G)).mp
  rw [Category.comp_id]
  exact h.symm

end Langlands.Geometry.EtaleAbsoluteFrobenius
