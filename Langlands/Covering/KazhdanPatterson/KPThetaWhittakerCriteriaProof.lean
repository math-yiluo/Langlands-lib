import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaKFiniteProof

namespace Langlands.KazhdanPatterson

universe u

/-- Kazhdan and Patterson, Theorem II.2.5. -/
theorem kpThetaWhittakerCriteria : KPThetaWhittakerCriteriaStatement.{u} :=
  kpThetaWhittakerCriteria_of_kFinite kpThetaWhittakerCriteriaKFinite

end Langlands.KazhdanPatterson
