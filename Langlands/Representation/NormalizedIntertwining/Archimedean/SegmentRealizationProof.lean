import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReductionProof
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof

/-!
# The archimedean segment realization

`SegmentRealizationStatement` holds: the reduction `segmentRealizationReduction` applied to
the uniqueness of the ordered data of a real Langlands quotient,
`Langlands.Archimedean.realLanglandsQuotientUnique`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The archimedean realization of the reversal inside segments (MW §I.11, for `F = ℝ, ℂ`). -/
theorem segmentRealization : SegmentRealizationStatement :=
  segmentRealizationReduction Langlands.Archimedean.realLanglandsQuotientUnique.{0}

end Langlands.NormalizedIntertwining.Archimedean
