import Langlands.Geometry.LambdaAdicIntegralPushforwardComparison
import Langlands.Geometry.LambdaAdicRationalPushforwardComparison

/-!
# The proper λ-adic cohomology comparison
-/

universe u

namespace Langlands.Geometry.LambdaAdicRealization

/-- Étale λ-adic cohomology on a proper scheme agrees with the cohomology of the
derived pushforward of the ambient realization, compatibly with the pullback in the
comparison statement. -/
theorem properLambdaAdicComparison : ProperLambdaAdicComparisonStatement.{u} :=
  properLambdaAdicComparisonReduction rationalPushforwardComparisonStatement
    integralPushforwardComparisonStatement

end Langlands.Geometry.LambdaAdicRealization
