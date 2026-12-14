import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerContinuationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationKFiniteFromGlobal

namespace Langlands.KazhdanPatterson

universe u

/-- Kazhdan–Patterson, Corollary II.2.4, for sections finite under the
archimedean compact subgroup. -/
theorem kpFiniteWhittakerContinuationKFinite :
    KPFiniteWhittakerContinuationKFiniteStatement.{u} :=
  kpFiniteWhittakerContinuationKFinite_of_eisensteinWhittakerContinuationKFinite
    kpEisensteinWhittakerContinuationKFinite.{u}

end Langlands.KazhdanPatterson
