import Langlands.Geometry.LambdaAdicIntegralPushforwardComparison
import Langlands.Geometry.LambdaAdicProperPushforwardComparison
import Langlands.Geometry.LambdaAdicRationalPushforwardComparison
import Langlands.Geometry.ProEtaleTorsorTracePullbackProof

universe u wX wY wR

namespace Langlands.Geometry.LambdaAdicRealization

/-- The λ-adic cohomology comparison respects canonical pullbacks and torsor traces. -/
theorem canonicalCohomologyComparison :
    CanonicalCohomologyComparisonStatement.{u, wX, wY, wR} :=
  cohomologyComparisonTraceReduction
    (cohomologyPullbackReduction properPushforwardComparisonStatement
      (properLambdaAdicComparisonReduction rationalPushforwardComparisonStatement
        integralPushforwardComparisonStatement))
    proEtaleTorsorTracePullback

end Langlands.Geometry.LambdaAdicRealization
