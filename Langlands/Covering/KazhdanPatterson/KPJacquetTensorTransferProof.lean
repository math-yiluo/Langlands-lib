import Langlands.Covering.KazhdanPatterson.KPJacquetTensorTransferReduction
import Langlands.Covering.KazhdanPatterson.KPJacquetStarFormulaProof
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviStarDetection
import Langlands.Covering.KazhdanPatterson.KPTensorStarTraceProof

namespace Langlands.KazhdanPatterson

/-- Transfer to a standard Levi and comparison of the supplied tensor factors. -/
theorem kpJacquetTensorTransfer : KPJacquetTensorTransferStatement :=
  kpJacquetTensorTransfer_of_star kpJacquetStarFormula kpCoveredLeviStarDetection
    kpTensorStarTrace

end Langlands.KazhdanPatterson
