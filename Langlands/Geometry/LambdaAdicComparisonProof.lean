import Langlands.Geometry.LambdaAdicComparisonReductionProof
import Langlands.Geometry.LisseInverseImageProof
import Langlands.Geometry.CohomologyEventuallyZeroProof
import Langlands.Geometry.LambdaAdicLevelUnits
import Langlands.Geometry.LambdaAdicCohomologyNegative
import Langlands.Geometry.LambdaAdicStalkOffZero
import Langlands.Geometry.LambdaAdicAmbientBounded
import Langlands.Geometry.LambdaAdicCohomologyFinite
import Langlands.Geometry.LambdaAdicCoherentComparison

universe u wX wY wR

namespace Langlands.Geometry.LambdaAdicRealization

/-- The λ-adic comparison for lisse reduction systems over an algebraic closure
of a finite field, with compatible cohomology and stalk isomorphisms. -/
theorem lambdaAdicComparison :
    LambdaAdicComparisonStatement.{u, wX, wY, wR} :=
  lambdaAdicComparisonReduction lisseInverseImage levelUnitsIso ambientBounded
    cohomologyNegativeStatement stalkOffZeroStatement cohomologyFiniteDimensionalStatement
    cohomologyEventuallyZero coherentComparison

end Langlands.Geometry.LambdaAdicRealization
