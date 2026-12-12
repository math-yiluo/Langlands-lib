import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientReductionProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningExistenceProof

/-! # Factorization of Kazhdan–Patterson intertwining integral continuations -/

namespace Langlands.KazhdanPatterson

universe u

/-- Every continuation of the Kazhdan–Patterson intertwining integral satisfies the
denominator-cleared factorization by completed root L-functions with a holomorphic coefficient
on the normalization strip. -/
theorem kpNormalizedIntertwiningCoefficient : KPNormalizedIntertwiningCoefficientStatement.{u} :=
  kpNormalizedIntertwiningCoefficientReduction.{u} kpNormalizedIntertwiningExistence.{u}

end Langlands.KazhdanPatterson
