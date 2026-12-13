import Langlands.Covering.KazhdanPatterson.KPTemperedClassificationReduction
import Langlands.Covering.KazhdanPatterson.KPEssentiallySquareIntegrableSegmentHeadProof
import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableProductTemperedProof
import Langlands.Covering.KazhdanPatterson.KPTemperedSquareIntegrableSummandProof

namespace Langlands.KazhdanPatterson

/-- Zou, Proposition 3.17. Classification of genuine irreducible tempered
representations of the Kazhdan–Patterson covers by square-integrable data. -/
theorem kpTemperedClassification : KPTemperedClassificationStatement :=
  kpTemperedClassification_of_squareIntegrableData
    kpEssentiallySquareIntegrableSegmentHead
    kpSquareIntegrableProductTempered
    kpTemperedSquareIntegrableSummand

end Langlands.KazhdanPatterson
