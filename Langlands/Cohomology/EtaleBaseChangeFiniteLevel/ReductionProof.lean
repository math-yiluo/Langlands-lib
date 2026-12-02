import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.ReductionStatement
import Langlands.Geometry.EtaleDerivedResolutionLift
import Langlands.Cohomology.AcyclicResolution.ComparisonProof
import Langlands.Cohomology.AcyclicResolution.Lift
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Etale.Field
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Reduction of finite-level descent of étale cohomology classes

Proof of `BaseChangeCohomologyFiniteLevelReductionStatement`.
-/

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleDerivedGlobalPullback

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u wE wL wR

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

/-- For an intermediate field `E` of a separable extension `L / K` with `E`
finite over `K`, the projection `u_E : X_E ⟶ X` is étale. -/
theorem etale_levelProjection [Algebra.IsSeparable K L] (E : IntermediateField K L)
    [FiniteDimensional K E] : Etale (levelProjection f E) := by
  have : Algebra.FinitePresentation K E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Etale (Spec.algebraMap K E) := by
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr
      ⟨Algebra.FormallyEtale.of_isSeparable K E, inferInstance⟩
  infer_instance

variable (R : Type u) [CommRing R]

/-- The natural transformation `p_E^* u_E^* ⟶ π^*` whose components are
`levelCoefficientIso`. -/
def levelCoefficientNatTrans (E : IntermediateField K L) :
    inverseImage (levelProjection f E) R ⋙ inverseImage (levelMap f E) R ⟶
      inverseImage (geometricProjection (L := L) f) R :=
  (inverseImageComp R (levelProjection f E) (levelMap f E)).hom ≫
    (inverseImageCongr R (levelMap_levelProjection f E)).hom

theorem levelCoefficientNatTrans_app (E : IntermediateField K L) (A : ModuleSheaf X R) :
    (levelCoefficientNatTrans f R E).app A = (levelCoefficientIso f R E A).hom :=
  rfl

/-- On a complex `K` of sheaves on `X`, global-section pullback along
`p_E : X_L ⟶ X_E` with the coefficient isomorphisms `p_E^* u_E^* ≅ π^*`,
as a cochain map `Γ(X_E, u_E^* K) ⟶ Γ(X_L, π^* K)`. -/
def levelSectionsMap (E : IntermediateField K L) (K : CochainComplex (ModuleSheaf X R) ℕ) :
    ((sections (levelScheme f E) R).mapHomologicalComplex _).obj
        (((inverseImage (levelProjection f E) R).mapHomologicalComplex _).obj K) ⟶
      ((sections (geometricScheme (L := L) f) R).mapHomologicalComplex _).obj
        (((inverseImage (geometricProjection (L := L) f) R).mapHomologicalComplex _).obj K) :=
  (NatTrans.mapHomologicalComplex (sectionsPullback (levelMap f E) R) _).app
      (((inverseImage (levelProjection f E) R).mapHomologicalComplex _).obj K) ≫
    ((sections (geometricScheme (L := L) f) R).mapHomologicalComplex _).map
      ((NatTrans.mapHomologicalComplex (levelCoefficientNatTrans f R E) _).app K)

theorem levelSectionsMap_f (E : IntermediateField K L)
    (K : CochainComplex (ModuleSheaf X R) ℕ) (n : ℕ) :
    (levelSectionsMap f R E K).f n =
      sectionsPullbackWithCoefficients (levelMap f E) R
        (levelCoefficientIso f R E (K.X n)).hom :=
  rfl

/-- Cohomology pullback along `p_E` with the coefficient isomorphism
`p_E^* u_E^* A ≅ π^* A`, on classes represented with the image of an injective
resolution `I` of `A`, is the homology of `levelSectionsMap` followed by the
comparison map of any augmentation-compatible lift of `π^* I` to an injective
resolution of `π^* A`. -/
theorem levelCohomologyPullback_resolution (E : IntermediateField K L)
    [Etale (levelProjection f E)]
    [HasDerivedCategory.{wE} (ModuleSheaf (levelScheme f E) R)]
    [HasDerivedCategory.{wL} (ModuleSheaf (geometricScheme (L := L) f) R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
    {A : ModuleSheaf X R} (I : InjectiveResolution A)
    (I'' : InjectiveResolution ((inverseImage (geometricProjection (L := L) f) R).obj A))
    (μ : ((inverseImage (geometricProjection (L := L) f) R).mapHomologicalComplex _).obj
      I.cocomplex ⟶ I''.cocomplex)
    (hμ : AcyclicResolution.mapResolutionAugmentation
      (inverseImage (geometricProjection (L := L) f) R) I.ι ≫ μ = I''.ι) (d : ℕ) :
    ((DerivedComparison.mapInjectiveResolution (inverseImage (levelProjection f E) R)
        I).isoRightDerivedObj (sections (levelScheme f E) R) d).inv ≫
      cohomologyPullbackWithCoefficients (levelMap f E) R d (levelCoefficientIso f R E A).hom =
    HomologicalComplex.homologyMap (levelSectionsMap f R E I.cocomplex) d ≫
      AcyclicResolution.comparison (sections (geometricScheme (L := L) f) R) I'' μ d := by
  let J := DerivedComparison.mapInjectiveResolution (inverseImage (levelProjection f E) R) I
  let I' := injectiveResolution ((inverseImage (levelMap f E) R).obj
    ((inverseImage (levelProjection f E) R).obj A))
  let ε := AcyclicResolution.mapResolutionAugmentation (inverseImage (levelMap f E) R) J.ι
  have : QuasiIso ε := by
    dsimp only [ε, AcyclicResolution.mapResolutionAugmentation]
    infer_instance
  let lam := AcyclicResolution.lift ε (𝟙 _) I'.ι
  have hlam : ε ≫ lam = I'.ι := AcyclicResolution.comp_lift_id ε I'
  have hc := cohomologyPullback_resolutionLift (levelMap f E) R J I' lam hlam d
  let t := (NatTrans.mapHomologicalComplex (levelCoefficientNatTrans f R E) _).app I.cocomplex
  have hg : ε ≫ t = (CochainComplex.single₀ _).map (levelCoefficientIso f R E A).hom ≫
      AcyclicResolution.mapResolutionAugmentation
        (inverseImage (geometricProjection (L := L) f) R) I.ι := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [ε, t, HomologicalComplex.comp_f, AcyclicResolution.mapResolutionAugmentation_f_zero,
      CochainComplex.single₀_map_f_zero, NatTrans.mapHomologicalComplex_app_f]
    rw [DerivedComparison.mapInjectiveResolution_ι_f_zero, ← levelCoefficientNatTrans_app]
    exact (levelCoefficientNatTrans f R E).naturality (I.ι.f 0)
  have hn := AcyclicResolution.comparison_naturality
    (sections (geometricScheme (L := L) f) R) ε _ (levelCoefficientIso f R E A).hom t hg
    lam μ hlam hμ d
  simp only [cohomologyPullbackWithCoefficients]
  rw [← Category.assoc, hc, Category.assoc]
  erw [← hn]
  simp only [levelSectionsMap, HomologicalComplex.homologyMap_comp, Functor.comp_map,
    HomologicalComplex.homologyFunctor_map, Category.assoc]
  rfl

/-- **Reduction of finite-level descent to degree zero and acyclicity.** -/
theorem baseChangeCohomologyFiniteLevelReduction [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f]
    [HasDerivedCategory.{wL} (ModuleSheaf (geometricScheme (L := L) f) R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] :
    BaseChangeCohomologyFiniteLevelReductionStatement (L := L) f R := by
  intro hS hV A d c
  let I := injectiveResolution A
  let η := AcyclicResolution.mapResolutionAugmentation
    (inverseImage (geometricProjection (L := L) f) R) I.ι
  have : QuasiIso η := by
    dsimp only [η, AcyclicResolution.mapResolutionAugmentation]
    infer_instance
  let I'' := injectiveResolution ((inverseImage (geometricProjection (L := L) f) R).obj A)
  let μ := AcyclicResolution.lift η (𝟙 _) I''.ι
  have hμ : η ≫ μ = I''.ι := AcyclicResolution.comp_lift_id η I''
  have hiso : IsIso (AcyclicResolution.comparison
      (sections (geometricScheme (L := L) f) R) I'' μ d) :=
    (acyclicResolutionComparisonStatement _ _ (sections (geometricScheme (L := L) f) R) _ _ η
      inferInstance (fun i n => hV _ (I.injective i) n) I'' μ hμ).2 d
  obtain ⟨w, hw⟩ : ∃ w, (HomologicalComplex.homologyπ
      (((sections (geometricScheme (L := L) f) R).mapHomologicalComplex _).obj
        (((inverseImage (geometricProjection (L := L) f) R).mapHomologicalComplex _).obj
          I.cocomplex)) d).hom w =
      (inv (AcyclicResolution.comparison
        (sections (geometricScheme (L := L) f) R) I'' μ d)).hom c :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance _
  have hz : ((sections (geometricScheme (L := L) f) R).map
      ((inverseImage (geometricProjection (L := L) f) R).map
        (I.cocomplex.d d (d + 1)))).hom
        ((HomologicalComplex.iCycles
          (((sections (geometricScheme (L := L) f) R).mapHomologicalComplex _).obj
            (((inverseImage (geometricProjection (L := L) f) R).mapHomologicalComplex _).obj
              I.cocomplex)) d).hom w) = 0 := by
    have h := congrArg (fun φ => φ.hom w) (HomologicalComplex.iCycles_d
      (((sections (geometricScheme (L := L) f) R).mapHomologicalComplex _).obj
        (((inverseImage (geometricProjection (L := L) f) R).mapHomologicalComplex _).obj
          I.cocomplex)) d (d + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    exact h
  obtain ⟨E, hfin, sE, hsE, hsE0⟩ := hS (I.cocomplex.d d (d + 1)) _ hz
  have := hfin
  have : Etale (levelProjection f E) := etale_levelProjection f E
  let := HasDerivedCategory.standard (ModuleSheaf (levelScheme f E) R)
  refine ⟨E, hfin, ?_⟩
  have hk : ModuleCat.ofHom (LinearMap.toSpanSingleton R _ sE) ≫
      (((sections (levelScheme f E) R).mapHomologicalComplex _).obj
        (((inverseImage (levelProjection f E) R).mapHomologicalComplex _).obj
          I.cocomplex)).d d (d + 1) = 0 := by
    ext
    simpa using hsE0
  let ζ := (HomologicalComplex.liftCycles
    (((sections (levelScheme f E) R).mapHomologicalComplex _).obj
      (((inverseImage (levelProjection f E) R).mapHomologicalComplex _).obj I.cocomplex))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ sE)) (d + 1) (by simp) hk).hom 1
  have hζ : (HomologicalComplex.iCycles
      (((sections (levelScheme f E) R).mapHomologicalComplex _).obj
        (((inverseImage (levelProjection f E) R).mapHomologicalComplex _).obj
          I.cocomplex)) d).hom ζ = sE := by
    have h := congrArg (fun φ => φ.hom 1) (HomologicalComplex.liftCycles_i
      (((sections (levelScheme f E) R).mapHomologicalComplex _).obj
        (((inverseImage (levelProjection f E) R).mapHomologicalComplex _).obj I.cocomplex))
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ sE)) (d + 1) (by simp) hk)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
    exact h.trans (one_smul R sE)
  refine ⟨((DerivedComparison.mapInjectiveResolution (inverseImage (levelProjection f E) R)
    I).isoRightDerivedObj (sections (levelScheme f E) R) d).inv.hom
      ((HomologicalComplex.homologyπ
        (((sections (levelScheme f E) R).mapHomologicalComplex _).obj
          (((inverseImage (levelProjection f E) R).mapHomologicalComplex _).obj
            I.cocomplex)) d).hom ζ), ?_⟩
  have key := levelCohomologyPullback_resolution f R E I I'' μ hμ d
  have hkey := congrArg (fun φ => φ.hom ((HomologicalComplex.homologyπ
    (((sections (levelScheme f E) R).mapHomologicalComplex _).obj
      (((inverseImage (levelProjection f E) R).mapHomologicalComplex _).obj
        I.cocomplex)) d).hom ζ)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hkey
  refine hkey.trans ?_
  have hcyc : (HomologicalComplex.cyclesMap (levelSectionsMap f R E I.cocomplex) d).hom ζ =
      w := by
    apply (ModuleCat.mono_iff_injective (HomologicalComplex.iCycles
      (((sections (geometricScheme (L := L) f) R).mapHomologicalComplex _).obj
        (((inverseImage (geometricProjection (L := L) f) R).mapHomologicalComplex _).obj
          I.cocomplex)) d)).mp inferInstance
    have h1 := congrArg (fun φ => φ.hom ζ)
      (HomologicalComplex.cyclesMap_i (levelSectionsMap f R E I.cocomplex) d)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1, hζ, levelSectionsMap_f]
    exact hsE
  have h2 := congrArg (fun φ => φ.hom ζ)
    (HomologicalComplex.homologyπ_naturality (levelSectionsMap f R E I.cocomplex) d)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  rw [hcyc] at h2
  refine (congrArg (fun x => (AcyclicResolution.comparison
    (sections (geometricScheme (L := L) f) R) I'' μ d).hom x) (h2.trans hw)).trans ?_
  exact congrArg (fun φ => φ.hom c) (IsIso.inv_hom_id (AcyclicResolution.comparison
    (sections (geometricScheme (L := L) f) R) I'' μ d))

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
