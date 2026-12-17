import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramAtPointReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientFactorizationProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImageAtPointProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientHolomorphyProof

/-!
# The archimedean segment diagram of normalized operators

Mœglin–Waldspurger (1989), §I.11, Proposition, pp. 640–643, for `GL_N(ℝ)` and `GL_N(ℂ)`
(`SegmentDiagramStatement`). The proof applies the reduction `segmentDiagramReduction` to the
proved inputs; the input at the point `s` is obtained from `segmentDiagramAtPointReduction`.
See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.11 (ii) at the point `s`, for `GL_N(ℝ)` and `GL_N(ℂ)`: the image equality and the
holomorphy assertions at `s`. -/
theorem segmentDiagramAtPoint_of_inputs : SegmentDiagramAtPointStatement :=
  segmentDiagramAtPointReduction Archimedean.unitaryHolomorphy restrictedCocycle
    segmentRealization segmentImageAtPoint segmentQuotientHolomorphy

/-- MW §I.11, Proposition, for `GL_N(ℝ)` and `GL_N(ℂ)`: the diagram of normalized intertwining
operators on segments of generic unitary blocks. -/
theorem segmentDiagram : SegmentDiagramStatement :=
  segmentDiagramReduction Archimedean.unitaryHolomorphy restrictedCocycle segmentRealization
    segmentQuotientFactorization segmentDiagramAtPoint_of_inputs

end Langlands.NormalizedIntertwining.Archimedean
