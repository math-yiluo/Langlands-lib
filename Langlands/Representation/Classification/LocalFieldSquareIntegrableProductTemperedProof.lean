import Langlands.Representation.Classification.LocalFieldSquareIntegrableProductTemperedReductionProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableReductionProof
import Langlands.AllFieldBZ.Representation.Classification.InductionEndpointCriterionProof
import Langlands.AllFieldBZ.Representation.Classification.OrderedSpecialEmbeddingProof
import Langlands.AllFieldBZ.Representation.Classification.UnlinkedSegmentHeadProductIrreducibleProof
import Langlands.AllFieldBZ.Representation.Classification.TemperedProductReduction
import Langlands.AllFieldBZ.Representation.Classification.TemperedExponentCriterionProof

namespace Langlands.Classification

open AllFieldBZ.Classification

/-- Jacquet's theorem for normalized products of irreducible square-integrable
representations over a nonarchimedean local field. -/
theorem localFieldSquareIntegrableProductTempered :
    LocalFieldSquareIntegrableProductTemperedStatement := by
  refine localFieldSquareIntegrableProductTemperedReduction
    (AllFieldBZ.segmentHeadSquareIntegrableReduction inductionEndpointCriterion
      orderedSpecialEmbedding)
    unlinkedSegmentHeadProductIrreducible ?_
  intro F _ _ _ _ n hn B V _ _ σ T h
  exact temperedProductReduction glTemperedExponentCriterion
    (AllFieldBZ.LocalFieldPackage.ofField F) T
    n hn B V σ (fun i => (h i).2)

end Langlands.Classification
