import Langlands.Geometry.LambdaAdicCoherentComparisonReductionProof
import Langlands.Geometry.LambdaAdicCanonicalPullbackProof
import Langlands.Geometry.LambdaAdicCanonicalPullbackCoherenceProof
import Langlands.Geometry.LambdaAdicCanonicalCohomologyComparisonProof
import Langlands.Geometry.LambdaAdicCanonicalStalkProof

universe u wX wY wR

namespace Langlands.Geometry.LambdaAdicRealization

/-- The canonical pullback isomorphisms give coherent realization data supporting
both the cohomology and the stalk comparisons. -/
theorem coherentComparison : CoherentComparisonStatement.{u, wX, wY, wR} :=
  coherentComparisonReduction canonicalPullbackIsIso canonicalPullbackCoherent
    canonicalCohomologyComparison canonicalStalkComparison

end Langlands.Geometry.LambdaAdicRealization
