import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableStatement
import Langlands.AllFieldBZ.Representation.Classification.InductionEndpointCriterionStatement
import Langlands.AllFieldBZ.Representation.Classification.OrderedSpecialEmbeddingStatement

/-! # Reduction of the segment-head classification to two general embedding results -/

namespace Langlands.AllFieldBZ

/-- The endpoint criterion and ordered special embeddings imply the five segment-head facts. -/
def SegmentHeadSquareIntegrableReductionStatement : Prop :=
  (∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData),
    Classification.InductionEndpointCriterionStatement.{0,0} F T) →
  (∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData),
    Classification.OrderedSpecialEmbeddingStatement.{0,0} F T) →
  SegmentHeadSquareIntegrableStatement

end Langlands.AllFieldBZ
