import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningSimpleDivisorProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCocycleProof

namespace Langlands.KazhdanPatterson

universe u

/-- On the divisor of a positive root α in the strip, the normalized operators for
`w * s_α` and `w` agree on values of flat families. -/
theorem kpNormalizedIntertwiningDivisor : KPNormalizedIntertwiningDivisorStatement.{u} :=
  kpNormalizedIntertwiningDivisorStatement_of_inputs
    kpNormalizedIntertwiningSimpleDivisor kpNormalizedIntertwiningCocycle

end Langlands.KazhdanPatterson
