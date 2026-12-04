import Langlands.Cohomology.ArtinComparison.ConstantEffacement
import Langlands.Cohomology.ArtinComparison.ConstantEffacementDegreeOne
import Langlands.Cohomology.ArtinComparison.DegreeZeroComparison
import Langlands.Cohomology.ArtinComparison.Effacement

/-! # Artin comparison from its three geometric inputs -/

namespace Langlands.Cohomology.ArtinComparison

/-- The three geometric inputs of the smooth Artin comparison: pointed Zariski
neighborhoods of smooth affine complex schemes of positive relative dimension that
are elementary fibrations over smooth affine bases, the classical cohomology rows
of an elementary fibration over a smooth affine base with finite constant
coefficients, and the algebraization of finite covering spaces of the complex
points of smooth affine complex schemes. -/
def ArtinComparisonGeometricInputsStatement : Prop :=
  ArtinElementaryFibrationNeighborhoodStatement ∧ ArtinElementaryFibrationRowsStatement ∧
    AffineRiemannExistenceStatement

/-- The three geometric inputs imply the Artin comparison between étale and
classical cohomology of finite locally constant étale module sheaves on smooth
quasi-compact complex schemes. -/
theorem artinCohomologyComparison_of_geometricInputs
    (h : ArtinComparisonGeometricInputsStatement) : ArtinCohomologyComparisonStatement :=
  artinCohomologyComparison_of_unit_and_acyclic artinComparisonUnit
    (artinComparisonHigherDirectImage_of_effacement
      (artinEtaleLocalEffacement_of_constant
        (artinConstantLocalEffacement_of_elementaryFibrations h.1 h.2.1
          (artinConstantLocalEffacementDegreeOne_of_affineRiemannExistence h.2.2))))

end Langlands.Cohomology.ArtinComparison
