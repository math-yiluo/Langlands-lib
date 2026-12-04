import Langlands.Cohomology.ArtinComparison.ConnectedAnalytification
import Langlands.Cohomology.ArtinComparison.ConnectedComplexPoints

/-! # Degree-zero Artin comparison for smooth complex schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

/-- The comparison unit is invertible on finite locally constant étale module sheaves. -/
theorem artinComparisonUnit : ArtinComparisonUnitStatement :=
  artinComparisonUnit_of_connectedAnalytification (fun X _ _ hX => by
    have := hX
    exact connectedSpace_complexPoints_of_smooth X)

/-- The natural comparison in degree zero on the two actual cohomology functors. -/
def degreeZeroCohomologyComparison (X : Over (Spec (.of ℂ))) [Smooth X.hom] [QuasiCompact X.hom]
    (R : Type) [CommRing R] :
    finiteLocallyConstantInclusion X.left R ⋙ cohomology X.left R 0 ≅
      finiteLocallyConstantInclusion X.left R ⋙ inverseImage X R ⋙
        TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R 0 :=
  cohomologyZeroIsoOfUnit X R (artinComparisonUnit X R)

end Langlands.Cohomology.ArtinComparison
