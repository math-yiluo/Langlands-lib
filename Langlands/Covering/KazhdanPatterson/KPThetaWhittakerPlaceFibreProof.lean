import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceFibreReduction
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceCorrectionProof

namespace Langlands.KazhdanPatterson

universe u

/-- The fibre identity for Whittaker coefficients when one place is added to `S`. -/
theorem kpThetaWhittakerPlaceFibreStatement : KPThetaWhittakerPlaceFibreStatement.{u} :=
  kpThetaWhittakerPlaceFibreStatement_of_splitting
    kpThetaWhittakerPlaceSplittingStatement kpThetaWhittakerPlaceCorrection

end Langlands.KazhdanPatterson
