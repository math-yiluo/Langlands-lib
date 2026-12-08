import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionDenominatorTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtension

/-!
# Inversion product denominators for real and complex general linear groups

`inversionDenominator` proves `InversionDenominatorStatement`: the normalized intertwining
operators of irreducible admissible blocks over `ℝ` and `ℂ` have meromorphic presentations whose
denominators are products of entire functions of the inversion differences.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- **`InversionDenominatorStatement`**: for `GL_N(ℝ)` and `GL_N(ℂ)`, the normalized
intertwining operator of every permutation of irreducible admissible blocks has a normalized
presentation whose denominator is a product, over the inversions of the permutation, of
nonzero entire functions of the corresponding parameter differences. -/
theorem inversionDenominator : InversionDenominatorStatement :=
  inversionDenominator_of_distributionQuotient
    ⟨BlockPrincipalSeriesQuotient.principalSeriesDistributionQuotientFor_real,
      BlockPrincipalSeriesQuotient.principalSeriesDistributionQuotientFor_complex_of_banachExtension
        complexPrincipalSeriesBanachExtension.{0}⟩

end Langlands.NormalizedIntertwining.Archimedean
