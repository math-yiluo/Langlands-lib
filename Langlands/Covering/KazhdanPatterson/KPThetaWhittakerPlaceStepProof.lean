import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepReduction
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceFibreProof

namespace Langlands.KazhdanPatterson

universe u

/-- Restricting a Whittaker coefficient function from `insert v S` to `S` and
    multiplying by the correction at `v` gives a coefficient function at `S`. -/
theorem kpThetaWhittakerPlaceStep : KPThetaWhittakerPlaceStepStatement.{u} :=
  kpThetaWhittakerPlaceStepStatement_of_fibre kpThetaWhittakerPlaceFibreStatement

end Langlands.KazhdanPatterson
