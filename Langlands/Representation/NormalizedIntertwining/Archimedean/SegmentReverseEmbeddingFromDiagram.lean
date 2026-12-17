import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentDiagramProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedHermitianTransposeProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientDeterminantTwist
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientHermitianDualProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentReverseEmbeddingReductionProof

/-!
# Reverse segment embedding from the segment diagram

Determinant twists give reflected quotients, and Hermitian duality supplies
their pairings with the original quotients. Transposing the surjection from
the segment diagram gives the reverse embedding.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The discrete-series segment diagram implies the reverse embedding over both
archimedean fields. -/
theorem discreteSeriesSegmentReverseEmbedding_of_diagram
    (hD : DiscreteSeriesSegmentDiagramStatement) :
    DiscreteSeriesSegmentReverseEmbeddingStatement := by
  exact ⟨reverseEmbedding_of_inputs hD.1
      (fun _ _ _ _ _ _ _ _ hJ => exists_reflectedSegmentQuotient hJ)
      segmentQuotientHermitianDual.1 inducedHermitianTranspose.1,
    reverseEmbedding_of_inputs hD.2
      (fun _ _ _ _ _ _ _ _ hJ => exists_reflectedSegmentQuotient hJ)
      segmentQuotientHermitianDual.2 inducedHermitianTranspose.2⟩

/-- The product of the given segment quotients embeds in the induction of the
discrete series blocks in increasing order of exponents over `ℝ` and `ℂ`. -/
theorem discreteSeriesSegmentReverseEmbedding :
    DiscreteSeriesSegmentReverseEmbeddingStatement :=
  discreteSeriesSegmentReverseEmbedding_of_diagram discreteSeriesSegmentDiagram

end Langlands.NormalizedIntertwining.Archimedean
