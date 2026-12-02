import Langlands.Cohomology.ArtinComparison.InverseImage
import Langlands.Cohomology.EtaleFiniteness.ProperStatement
import Langlands.Cohomology.TopologicalDerivedSections

/-! # Artin comparison for finite locally constant coefficients -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Cohomology.ArtinComparison

/-- The full inclusion of finite locally constant étale module sheaves. -/
abbrev finiteLocallyConstantInclusion (X : Scheme) (R : Type) [CommRing R] :=
  ObjectProperty.ι
    (fun F : Langlands.Geometry.EtaleDerivedSections.ModuleSheaf X R =>
      IsFiniteLocallyConstantEtaleSheaf F)

/-- Artin's comparison for smooth finite type complex schemes and finite locally constant
coefficients, natural in the étale coefficient sheaf. See SGA 4, Tome 3, Exposé XI,
Théorème 4.4(iii), and Exposé XVI, Théorème 4.1. -/
def ArtinCohomologyComparisonStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [QuasiCompact X.hom]
    (R : Type) [CommRing R] (i : ℕ),
    Nonempty (finiteLocallyConstantInclusion X.left R ⋙
        Langlands.Geometry.EtaleDerivedSections.cohomology X.left R i ≅
      finiteLocallyConstantInclusion X.left R ⋙ inverseImage X R ⋙
        TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R i)

end Langlands.Cohomology.ArtinComparison
