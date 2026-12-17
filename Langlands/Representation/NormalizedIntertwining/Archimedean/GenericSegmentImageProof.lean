import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentDiagramProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHeadProductIrreducibleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientExistenceProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointProof

/-!
# Images of longest archimedean normalized operators on segments of a generic unitary block

Mœglin–Waldspurger (1989), §I.11, before the Proposition, for `GL_N(ℝ)` and `GL_N(ℂ)`.
The reduction `genericSegmentImageReduction` applied to proofs of its five inputs.
See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.11, before the Proposition, for `GL_{n+1}(ℝ)` and for `GL_{n+1}(ℂ)`: the longest
normalized operator on copies of a generic unitarizable block along a segment is holomorphic,
and its image is irreducible and isomorphic to the product of the segment quotients. -/
theorem genericSegmentImage : GenericSegmentImageStatement :=
  genericSegmentImageReduction temperedHolomorphy discreteSeriesSegmentDiagram
    segmentHeadProductIrreducible segmentQuotientExistence refinedIntertwiningAtPoint

end Langlands.NormalizedIntertwining.Archimedean
