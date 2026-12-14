import Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningExistenceProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningDivisorProof

namespace Langlands.KazhdanPatterson

universe u

/-- On the divisor of a positive root `α` in the strip, the normalized coefficients for
`w` and `w * s_α` agree after multiplication by their respective height characters. -/
theorem kpNormalizedCoefficientDivisor : KPNormalizedCoefficientDivisorStatement.{u} :=
  kpNormalizedCoefficientDivisorStatement_of_operators
    kpNormalizedIntertwiningExistence kpNormalizedIntertwiningDivisor

end Langlands.KazhdanPatterson
