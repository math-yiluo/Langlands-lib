import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs

/-!
# Reduction of the archimedean segment diagram for discrete series to its inputs

Mœglin–Waldspurger (1989), §I.8, Lemma (ii), p. 634, for discrete series blocks over `F = ℝ`
and `F = ℂ` (`DiscreteSeriesSegmentDiagramStatement`) follows from Proposition I.10 for
discrete series (`DiscreteSeriesHolomorphyStatement`), the cocycle relation along a parameter
map (`RestrictedCocycleStatement`) and the three other inputs of
`Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs`.
See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.8, Lemma (ii), for discrete series, for `GL_N(ℝ)` and `GL_N(ℂ)`, follows from MW
Proposition I.10 for discrete series, the cocycle relation §I.1 (1) for restricted families,
the realization of `I(J, t)` as the image of `N(w, w'π', w'λ'(t))`, the factorization of
`N(σw, w'π', w'λ'(t))` through that image, and the image and holomorphy assertions of
§I.8 (ii) at the point `s`. -/
def DiscreteSeriesSegmentDiagramReductionStatement : Prop :=
  DiscreteSeriesHolomorphyStatement →
  RestrictedCocycleStatement →
  DiscreteSeriesSegmentRealizationStatement →
  DiscreteSeriesSegmentQuotientFactorizationStatement →
  DiscreteSeriesSegmentDiagramAtPointStatement →
  DiscreteSeriesSegmentDiagramStatement

end Langlands.NormalizedIntertwining.Archimedean
