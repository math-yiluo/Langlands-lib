import Langlands.AlgebraicGeometry.Modules.CohomologyBaseChange
import Langlands.Cohomology.ArtinComparison.DirectImage
import Langlands.Cohomology.ArtinComparison.InverseImageExact
import Langlands.Cohomology.ArtinComparison.Statement

/-! # The Leray reduction for Artin comparison -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Cohomology.AcyclicResolution

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

/-- The Artin comparison unit is invertible on finite locally constant étale coefficients. -/
def UnitIsIso : Prop :=
  ∀ F : ModuleSheaf X.left R, IsFiniteLocallyConstantEtaleSheaf F →
    IsIso ((adjunction X R).unit.app F)

/-- Analytified finite locally constant coefficients are acyclic for classical direct image. -/
def HasAcyclicInverseImage : Prop :=
  ∀ F : ModuleSheaf X.left R, IsFiniteLocallyConstantEtaleSheaf F → ∀ q : ℕ,
    IsZero ((higherDirectImage X R (q + 1)).obj ((inverseImage X R).obj F))

private def restrictedUnitIso (h : UnitIsIso X R) :
    finiteLocallyConstantInclusion X.left R ≅
      finiteLocallyConstantInclusion X.left R ⋙ inverseImage X R ⋙ directImage X R := by
  let I := finiteLocallyConstantInclusion X.left R
  let η : I ⟶ I ⋙ inverseImage X R ⋙ directImage X R :=
    (Functor.rightUnitor I).inv ≫ Functor.whiskerLeft I (adjunction X R).unit
  haveI : ∀ A, IsIso (η.app A) := fun A => by
    change IsIso (𝟙 _ ≫ (adjunction X R).unit.app A.obj)
    rw [Category.id_comp]
    exact h A.obj A.property
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  exact asIso η

/-- The unit suffices for the comparison of zeroth cohomology. -/
def cohomologyZeroIsoOfUnit (hunit : UnitIsIso X R) :
    finiteLocallyConstantInclusion X.left R ⋙ cohomology X.left R 0 ≅
      finiteLocallyConstantInclusion X.left R ⋙ inverseImage X R ⋙
        TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R 0 := by
  let I := finiteLocallyConstantInclusion X.left R
  let L := inverseImage X R
  exact Functor.isoWhiskerLeft I (cohomologyZeroIso X.left R) ≪≫
    Functor.isoWhiskerRight (restrictedUnitIso X R hunit) (sections X.left R) ≪≫
    Functor.isoWhiskerLeft (I ⋙ L) (directImageSectionsIso X R) ≪≫
    Functor.isoWhiskerLeft (I ⋙ L)
      (TopologicalDerivedSections.ordinaryCohomologyZeroIso (complexPoints X) R).symm

private def lerayIso (h : HasAcyclicInverseImage X R) (n : ℕ) :
    finiteLocallyConstantInclusion X.left R ⋙ inverseImage X R ⋙
        TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R n ≅
      finiteLocallyConstantInclusion X.left R ⋙ inverseImage X R ⋙ directImage X R ⋙
        cohomology X.left R n := by
  let I := finiteLocallyConstantInclusion X.left R
  let L := inverseImage X R
  let G := sections X.left R
  let e := directImageSectionsIso X R
  let μ : I ⋙ L ⋙ TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R n ⟶
      I ⋙ L ⋙ directImage X R ⋙ cohomology X.left R n :=
    { app A := compComparison G e (L.obj A.obj) (h A.obj A.property) n
      naturality {A B} a := compComparison_naturality G e (L.map (I.map a))
        (h A.obj A.property) (h B.obj B.property) n }
  haveI : ∀ A, IsIso (μ.app A) := fun A => by
    change IsIso (compComparison G e (L.obj A.obj) (h A.obj A.property) n)
    refine isIso_compComparison G e (L.obj A.obj) (h A.obj A.property) ?_ n
    intro J hJ q
    have : Injective ((directImage X R).obj J) :=
      (directImage X R).injective_obj_of_injective hJ
    exact G.isZero_rightDerived_obj_injective_succ q ((directImage X R).obj J)
  letI : IsIso μ := NatIso.isIso_of_isIso_app μ
  exact asIso μ

/-- Artin's natural cohomology comparison from the unit isomorphism and
acyclicity for classical direct image. -/
def cohomologyIsoOfUnitAndAcyclic (hunit : UnitIsIso X R)
    (hacyclic : HasAcyclicInverseImage X R) (n : ℕ) :
    finiteLocallyConstantInclusion X.left R ⋙ cohomology X.left R n ≅
      finiteLocallyConstantInclusion X.left R ⋙ inverseImage X R ⋙
        TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R n :=
  Functor.isoWhiskerRight (restrictedUnitIso X R hunit) (cohomology X.left R n) ≪≫
    Functor.associator (finiteLocallyConstantInclusion X.left R)
      (inverseImage X R ⋙ directImage X R) (cohomology X.left R n) ≪≫
    Functor.isoWhiskerLeft (finiteLocallyConstantInclusion X.left R)
      (Functor.associator (inverseImage X R) (directImage X R) (cohomology X.left R n)) ≪≫
    (lerayIso X R hacyclic n).symm

/-- The degree-zero input to Leray for smooth finite type complex schemes. -/
def ArtinComparisonUnitStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [QuasiCompact X.hom]
    (R : Type) [CommRing R], UnitIsIso X R

/-- The positive-degree input to Leray for smooth finite type complex schemes. -/
def ArtinComparisonHigherDirectImageStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [QuasiCompact X.hom]
    (R : Type) [CommRing R], HasAcyclicInverseImage X R

/-- The two geometric inputs imply the Artin comparison on the actual cohomology functors. -/
theorem artinCohomologyComparison_of_unit_and_acyclic
    (hunit : ArtinComparisonUnitStatement) (hacyclic : ArtinComparisonHigherDirectImageStatement) :
    ArtinCohomologyComparisonStatement := by
  intro X _ _ R _ n
  exact ⟨cohomologyIsoOfUnitAndAcyclic X R (hunit X R) (hacyclic X R) n⟩

end Langlands.Cohomology.ArtinComparison
