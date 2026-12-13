import Langlands.Covering.KazhdanPatterson.KPHeadMaximalJacquetLiftReduction
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableProof
import Langlands.Covering.KazhdanPatterson.KPJacquetTensorTransferProof

namespace Langlands.KazhdanPatterson

/-- The segment determines maximal Jacquet nonvanishing for its genuine lift
and the ordered cut for any supplied tensor realization with segment lifts. -/
theorem kpHeadMaximalJacquetLift : KPHeadMaximalJacquetLiftStatement :=
  kpHeadMaximalJacquetLift_of_transfer AllFieldBZ.segmentHeadSquareIntegrable
    kpJacquetTensorTransfer

end Langlands.KazhdanPatterson
