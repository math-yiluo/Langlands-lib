import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableReductionProof
import Langlands.AllFieldBZ.Representation.Classification.InductionEndpointCriterionProof
import Langlands.AllFieldBZ.Representation.Classification.OrderedSpecialEmbeddingProof

/-! # Segment heads and essential square-integrability over nonarchimedean local fields -/

namespace Langlands.AllFieldBZ

/-- Segment heads classify the essentially square-integrable irreducibles in positive rank.
They exist, are unique up to equivalence for a fixed segment, and have the prescribed
central character on roots of unity. -/
theorem segmentHeadSquareIntegrable : SegmentHeadSquareIntegrableStatement :=
  segmentHeadSquareIntegrableReduction
    Classification.inductionEndpointCriterion.{0, 0}
    Classification.orderedSpecialEmbedding.{0, 0}

end Langlands.AllFieldBZ
