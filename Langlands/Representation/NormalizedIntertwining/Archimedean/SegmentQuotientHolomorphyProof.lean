import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionDenominatorProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedAdmissibilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReductionProof
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof

/-!
# Holomorphy of the quotient operators in the archimedean segment diagram

Mœglin–Waldspurger (1989), §I.8, p. 634, as used in §I.11 (ii), for `GL_N(ℝ)` and `GL_N(ℂ)`:
`A₄ = N(σw, w'π', w'λ'(·))` and the quotient operator `N_σ` are holomorphic at the point.
The proof feeds the four Library inputs to `segmentQuotientHolomorphy_of_inputs`.
See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.8, p. 634, in the diagram of §I.11 (ii): holomorphy of `A₄` and of `N_σ` at `s`,
for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
theorem segmentQuotientHolomorphy : SegmentQuotientHolomorphyStatement :=
  segmentQuotientHolomorphy_of_inputs (restrictedCocycle_of_normalizedCocycle normalizedCocycle)
    inversionDenominator inducedAdmissibility
    (segmentRealization_of_realLanglandsQuotientUnique
      Langlands.Archimedean.realLanglandsQuotientUnique.{0})

end Langlands.NormalizedIntertwining.Archimedean
