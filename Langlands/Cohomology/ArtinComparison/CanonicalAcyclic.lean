import Langlands.Cohomology.AdditiveAdjunction
import Langlands.Cohomology.ArtinComparison.CanonicalComparison
import Langlands.Cohomology.ArtinComparison.Leray
import Langlands.Cohomology.ExactBaseChange.ResolutionProof

/-! # The Leray criterion for the canonical Artin comparison map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
open Langlands.Cohomology.AcyclicResolution
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Γet" => sections X.left R
set_option hygiene false in
local notation "Γcl" => Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints X) (R := R)
set_option hygiene false in
local notation "L" => inverseImage X R
set_option hygiene false in
local notation "D" => directImage X R
local notation "c" => ComplexShape.up ℕ

private theorem counit_sectionsComparison (A : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) :
    (sectionsComparison X R).app ((D).obj A) ≫ (Γcl).map ((adjunction X R).counit.app A) =
      (directImageSectionsIso X R).hom.app A := by
  rw [sectionsComparison_app, Category.assoc, ← (directImageSectionsIso X R).hom.naturality]
  change (Γet).map ((adjunction X R).unit.app ((D).obj A)) ≫
    (Γet).map ((D).map ((adjunction X R).counit.app A)) ≫
      (directImageSectionsIso X R).hom.app A = _
  rw [← Functor.map_comp_assoc, Adjunction.right_triangle_components]
  let e : (Γet).obj ((D).obj A) ⟶ (Γcl).obj A := (directImageSectionsIso X R).hom.app A
  change (Γet).map (𝟙 ((D).obj A)) ≫ e = e
  calc
    _ = 𝟙 ((Γet).obj ((D).obj A)) ≫ e :=
      congrArg (fun g => g ≫ e) (CategoryTheory.Functor.map_id (Γet) ((D).obj A))
    _ = _ := Category.id_comp e

/-- The canonical comparison is invertible when the unit on the coefficient sheaf is
invertible and its analytification is acyclic for classical direct image. -/
theorem isIso_cohomologyComparison_of_unit_and_acyclic (F : ModuleSheaf X.left R)
    (hunit : IsIso ((adjunction X R).unit.app F))
    (hacyclic : ∀ q : ℕ, IsZero ((higherDirectImage X R (q + 1)).obj ((L).obj F))) (n : ℕ) :
    IsIso ((cohomologyComparison X R n).app F) := by
  let A := (L).obj F
  let J := injectiveResolution A
  let K := ((D).mapHomologicalComplex c).obj J.cocomplex
  let η := (adjunction X R).unit.app F
  let ε : (CochainComplex.single₀ _).obj F ⟶ K :=
    (CochainComplex.single₀ _).map η ≫ mapResolutionAugmentation D J.ι
  have : IsIso η := hunit
  have : QuasiIso (mapResolutionAugmentation D J.ι) := by
    rw [mapResolutionAugmentation_injectiveResolution]
    exact quasiIso_mapAugmentation D J hacyclic
  have : QuasiIso ε := by dsimp only [ε]; infer_instance
  let ψ : ((L).mapHomologicalComplex c).obj K ⟶ J.cocomplex :=
    (Langlands.Cohomology.complexAdjunctionCounit (adjunction X R) c).app J.cocomplex
  have hψ : mapResolutionAugmentation L ε ≫ ψ = J.ι := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    change (mapResolutionAugmentation L ε ≫ ψ).f 0 = J.ι.f 0
    simp only [HomologicalComplex.comp_f, mapResolutionAugmentation_f_zero, ε,
      CochainComplex.single₀_map_f_zero]
    let j : A ⟶ J.cocomplex.X 0 := J.ι.f 0
    change (L).map (η ≫ (D).map j) ≫ (adjunction X R).counit.app (J.cocomplex.X 0) = j
    have hnat : (L).map ((D).map j) ≫ (adjunction X R).counit.app (J.cocomplex.X 0) =
        (adjunction X R).counit.app A ≫ j :=
      (adjunction X R).counit.naturality j
    have htri : (L).map η ≫ (adjunction X R).counit.app A = 𝟙 A :=
      (adjunction X R).left_triangle_components F
    rw [Functor.map_comp, Category.assoc, hnat, ← Category.assoc, htri]
    exact Category.id_comp j
  let τ := (Functor.rightUnitor Γet).hom ≫ sectionsComparison X R
  let e := (Functor.mapHomologicalComplexCompIso (directImageSectionsIso X R) c).app J.cocomplex
  let Φ : ((𝟭 (ModuleCat.{0} R)).mapHomologicalComplex c).obj
        (((Γet).mapHomologicalComplex c).obj K) ⟶
      ((Γcl).mapHomologicalComplex c).obj J.cocomplex :=
    (Functor.mapHomologicalComplexIdIso (ModuleCat.{0} R) c).hom.app _ ≫ e.hom
  have hΦ (i : ℕ) : Φ.f i = τ.app (K.X i) ≫ (Γcl).map (ψ.f i) := by
    simpa [Φ, e, τ, K, ψ, Langlands.Cohomology.complexAdjunctionCounit] using
      (counit_sectionsComparison X R (J.cocomplex.X i)).symm
  have : IsIso Φ := by dsimp only [Φ]; infer_instance
  have : IsIso ((ExactBaseChange.baseChangeNatTrans τ n).app F) := by
    refine ExactBaseChange.isIso_baseChangeNatTrans_app_of_acyclic τ hψ hΦ ?_ ?_ n
    · intro i q
      have : Injective (K.X i) := (D).injective_obj_of_injective (J.injective i)
      exact (Γet).isZero_rightDerived_obj_injective_succ q (K.X i)
    · intro i q
      exact (Γcl).isZero_rightDerived_obj_injective_succ q (J.cocomplex.X i)
  change IsIso ((Functor.rightUnitor (cohomology X.left R n)).inv.app F ≫
    (ExactBaseChange.baseChangeNatTrans τ n).app F)
  infer_instance

/-- The canonical comparison is a natural isomorphism on finite locally constant
coefficients under the two geometric inputs. -/
def canonicalCohomologyIsoOfUnitAndAcyclic (hunit : UnitIsIso X R)
    (hacyclic : HasAcyclicInverseImage X R) (n : ℕ) :
    finiteLocallyConstantInclusion X.left R ⋙ cohomology X.left R n ≅
      finiteLocallyConstantInclusion X.left R ⋙ L ⋙
        TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R n := by
  let τ := Functor.whiskerLeft (finiteLocallyConstantInclusion X.left R) (cohomologyComparison X R n)
  haveI : ∀ A, IsIso (τ.app A) := fun A =>
    isIso_cohomologyComparison_of_unit_and_acyclic X R A.obj (hunit A.obj A.property)
      (hacyclic A.obj A.property) n
  haveI : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact asIso τ

end Langlands.Cohomology.ArtinComparison
