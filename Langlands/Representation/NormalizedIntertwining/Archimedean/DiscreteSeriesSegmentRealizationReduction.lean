import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImage

/-!
# Reduction of discrete series segment realization to the quotient-image theorem

The Langlands quotient-image assertion of Mœglin–Waldspurger §I.2 (1) is the
input identifying the individual segment quotients in the construction of
§I.8, p. 633. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- For `GL_N(ℝ)` and `GL_N(ℂ)`, the Langlands quotient-image assertion implies
the realization of the families induced from discrete series segment quotients. -/
def DiscreteSeriesSegmentRealizationReduction : Prop :=
  LanglandsQuotientImageStatement → DiscreteSeriesSegmentRealizationStatement

end Langlands.NormalizedIntertwining.Archimedean
