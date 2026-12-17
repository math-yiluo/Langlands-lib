import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHeadProductReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentDiagramProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernelProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentReverseEmbeddingReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientExistenceProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientHermitianDualProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedHermitianTransposeProof

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Mœglin–Waldspurger, Proposition I.9, for the triples `(δ_l, v_l + a, v_l + a + k)` of
Section I.11 over the real and complex fields: for irreducible admissible discrete series
blocks `δ_l` and `|v_l| < 1/2`, the product of blocks realizing the segment representations
`J(δ_l, v_l + a, v_l + a + k)` is an irreducible `(𝔤, K)`-module.

The dual form of Lemma I.8 (ii) used in step (4) of the proof is obtained from
`discreteSeriesSegmentReverseEmbedding_reduction` applied to Lemma I.8 (i)–(ii)
(`discreteSeriesSegmentDiagram`), the existence of segment quotients
(`segmentQuotientExistence`), their Hermitian duality (`segmentQuotientHermitianDual`) and the
Hermitian transposition of maps between inductions (`inducedHermitianTranspose`). -/
theorem segmentHeadProductIrreducible : SegmentHeadProductIrreducibleStatement :=
  segmentHeadProductIrreducibleReductionStatement discreteSeriesSegmentDiagram
    reverseInducedKernel
    (discreteSeriesSegmentReverseEmbedding_reduction discreteSeriesSegmentDiagram
      segmentQuotientExistence segmentQuotientHermitianDual inducedHermitianTranspose)

end Langlands.NormalizedIntertwining.Archimedean
