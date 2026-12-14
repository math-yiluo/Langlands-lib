import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteProof

namespace Langlands.KazhdanPatterson

universe u

/-- The Whittaker criteria of Theorem II.2.5 on compact-finite sections. -/
theorem kpThetaWhittakerCriteriaKFinite : KPThetaWhittakerCriteriaKFiniteStatement.{u} :=
  kpThetaWhittakerCriteriaKFinite_of_inputs kpThetaFiniteComponentKFinite
    kpExceptionalResidueKFinite kpThetaSemilocalWhittakerRankOneKFinite

end Langlands.KazhdanPatterson
