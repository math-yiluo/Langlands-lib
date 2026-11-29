import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameChartRepresentabilityReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameHilbertLocusProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicBundlePolarizationDeterminationProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameLocusBaseChangeProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameLocusIsoInvarianceProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameEmbeddingExistenceProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameEmbeddingUniquenessProof

/-!
# Representability of the projective frame charts of ordinary polarized moduli

A proof of `Langlands.AbelianScheme.PolarizedFiniteLevel.FrameChartRepresentabilityStatement`:
the Library's proved reduction `frameChartRepresentability_of_frameHilbertLocus` applied to the
proofs of its six inputs, all at universe `0`. See the paired Markdown.
-/

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

/-- **Frame charts are representable.** For every level `n ≥ 3` and every family `ρ` of
`6^g*d + 1` level coefficient tuples, the classes of ordinary polarized full-level data whose
frame locus for `ρ` is the whole base form a subfunctor of `moduliFunctor P g d n hd hn`
represented by a level base. -/
theorem frameChartRepresentability : FrameChartRepresentabilityStatement :=
  frameChartRepresentability_of_frameHilbertLocus frameHilbertLocus
    cubicBundlePolarizationDetermination.{0} frameLocusBaseChange.{0}
    frameLocusIsoInvariance.{0} frameEmbeddingExistence.{0} frameEmbeddingUniqueness.{0}

end Langlands.AbelianScheme.PolarizedFiniteLevel
