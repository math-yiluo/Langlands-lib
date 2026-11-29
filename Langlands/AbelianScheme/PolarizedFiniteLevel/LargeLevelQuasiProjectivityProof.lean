import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelQuasiProjectivityAmpleReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelAmpleQuasiFiniteReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelFiniteTypeChartReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelSeparatedDiscreteValuationReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelQuasiFiniteProjectiveBracketReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameChartFiniteTypeReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameLocusCoverReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameHilbertLocusProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicBundlePolarizationDeterminationProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameLocusIsoInvarianceProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameEmbeddingExistenceProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameEmbeddingUniquenessProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameLocusBaseChangeProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFieldEmbeddingProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.DiscreteValuationDatumUniquenessProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.TorsionBracketMapProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.TorsionConfigurationDeterminationProof
import Langlands.AlgebraicGeometry.Picard.AmpleHQuasiProjectiveProof
import Langlands.AlgebraicGeometry.Picard.QuasiFiniteAmplePullbackProof

/-!
# Eventual quasi-projectivity of fine moduli schemes of ordinary polarized full-level data

A proof of `Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelQuasiProjectivityStatement`,
assembled from the Library's proved reductions and proved statements. See the paired Markdown.
-/

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

/-- Every sufficiently large level base representing the ordinary polarized full-level moduli
functor is of finite type over `Spec ℤ[1/n]`: the frame charts are of finite type and finitely
many of them cover. -/
theorem largeLevelFiniteType : LargeLevelFiniteTypeStatement :=
  largeLevelFiniteType_of_frameChartFiniteType
    (frameChartFiniteType_of_frameHilbertLocus frameHilbertLocus
      cubicBundlePolarizationDetermination.{0} frameLocusIsoInvariance.{0}
      frameEmbeddingExistence.{0} frameEmbeddingUniqueness.{0})
    frameLocusBaseChange.{0}
    (frameLocusCover_of_cubicFieldEmbedding cubicFieldEmbedding.{0} frameLocusBaseChange.{0})

/-- **Eventual quasi-projectivity (Mumford–Fogarty–Kirwan, *Geometric Invariant Theory*,
Theorem 7.9).** For positive dimension and polarization index and every sufficiently large level
`n ≥ 3`, every level base representing the ordinary polarized full-level moduli functor is
quasi-compact over `Spec ℤ[1/n]` and admits an immersion over `Spec ℤ[1/n]` into a finite
projective space. -/
theorem largeLevelQuasiProjectivity : LargeLevelQuasiProjectivityStatement :=
  largeLevelQuasiProjectivity_of_ample
    Langlands.AlgebraicGeometry.Picard.ampleHQuasiProjective.{0}
    (largeLevelAmple_of_quasiFiniteProjective
      Langlands.AlgebraicGeometry.Picard.quasiFiniteAmplePullback.{0}
      largeLevelFiniteType
      (largeLevelSeparated_of_datumUniqueness largeLevelFiniteType
        discreteValuationDatumUniqueness.{0})
      (largeLevelQuasiFiniteProjective_of_torsionBrackets largeLevelFiniteType
        torsionBracketMap torsionConfigurationDetermination.{0}))

end Langlands.AbelianScheme.PolarizedFiniteLevel
