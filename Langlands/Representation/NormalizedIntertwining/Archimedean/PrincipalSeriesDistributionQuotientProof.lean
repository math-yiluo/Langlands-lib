import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtension

/-!
# Irreducible admissible blocks are distributional quotients of principal series

This module proves `PrincipalSeriesDistributionQuotient`: for `F = ℝ` and `F = ℂ`, the
`K`-finite functions of every irreducible admissible block of `GL_n(F)` are the image of the
`K`-finite functions of a principal series under a finite sum of compactly averaged
derivative operators (`distributionTransform`). See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Irreducible admissible blocks of `GL_n(ℝ)` and of `GL_n(ℂ)` are distributional quotients of
principal series. The real case is
`BlockPrincipalSeriesQuotient.principalSeriesDistributionQuotientFor_real`; the complex case
applies `BlockPrincipalSeriesQuotient.principalSeriesDistributionQuotientFor_complex_of_banachExtension`
to the Banach extension property `complexPrincipalSeriesBanachExtension` for Banach spaces in
`Type`. -/
theorem principalSeriesDistributionQuotient : PrincipalSeriesDistributionQuotient :=
  ⟨BlockPrincipalSeriesQuotient.principalSeriesDistributionQuotientFor_real,
    BlockPrincipalSeriesQuotient.principalSeriesDistributionQuotientFor_complex_of_banachExtension
      complexPrincipalSeriesBanachExtension⟩

end Langlands.NormalizedIntertwining.Archimedean
