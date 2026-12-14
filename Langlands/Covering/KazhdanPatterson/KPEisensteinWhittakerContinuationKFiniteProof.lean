import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerKFiniteUniformReduction

namespace Langlands.KazhdanPatterson

universe u

/-- Kazhdan–Patterson, Theorem II.2.3, parts 1 and 3, for sections finite under the
archimedean compact subgroup. -/
theorem kpEisensteinWhittakerContinuationKFinite :
    KPEisensteinWhittakerContinuationKFiniteStatement.{u} :=
  kpEisensteinWhittakerContinuationKFiniteStatement_of_uniform
    (kpEisensteinUniformHolomorphyKFinite_of_holomorphy
      kpEisensteinHolomorphyKFiniteStatement_holds.{u})

end Langlands.KazhdanPatterson
