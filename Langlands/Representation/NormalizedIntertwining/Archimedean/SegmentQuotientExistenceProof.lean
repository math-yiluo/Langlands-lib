import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSegmentQuotient

/-!
# Existence of the archimedean segment quotients `J(δ, a, a + k)`

For `GL_N(ℝ)` and `GL_N(ℂ)`, every segment quotient `J(δ, a, a + k)` of a discrete series
block `δ` is realized by a block. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Blocks realizing `J(δ, a, a + k)` exist for discrete series `δ`, for `GL_N(ℝ)` and for
`GL_N(ℂ)`. -/
theorem segmentQuotientExistence : SegmentQuotientExistenceStatement :=
  ⟨realSegmentQuotientExistence, complexSegmentQuotientExistence⟩

end Langlands.NormalizedIntertwining.Archimedean
