import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedAssembly
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtension

/-!
# Existence of presentations of `M(σ, π, ·)` over `ℝ` and `ℂ`

For `F = ℝ` or `ℂ`, every Haar measure on `F`, every block induction of irreducible admissible
blocks and every permutation `σ` of the blocks, the unnormalized intertwining operator
`M(σ, π, ·)` has a presentation (`UnnormalizedPresentationExistence`). The proof feeds the
distributional-quotient property of irreducible admissible blocks, proved over `ℝ` outright and
over `ℂ` from the Banach extension property of complex minimal principal series, into the
assembly `unnormalizedPresentationExistence_of_principalSeriesDistributionQuotient`.
See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open BlockPrincipalSeriesQuotient

/-- For `F = ℝ` and `F = ℂ`, every Haar measure `μ` on `F`, every block induction of irreducible
admissible blocks `π` of `GL_N(F)` and every permutation `σ` of the blocks, the operator
`M(σ, π, ·)` for `μ` has a presentation. -/
theorem unnormalizedPresentationExistence : UnnormalizedPresentationExistence :=
  unnormalizedPresentationExistence_of_principalSeriesDistributionQuotient
    ⟨principalSeriesDistributionQuotientFor_real,
      principalSeriesDistributionQuotientFor_complex_of_banachExtension
        complexPrincipalSeriesBanachExtension.{0}⟩

end Langlands.NormalizedIntertwining.Archimedean
