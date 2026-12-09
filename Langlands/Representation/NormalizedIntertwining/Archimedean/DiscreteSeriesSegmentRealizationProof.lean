import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphyProof

/-!
# Realization of the discrete series segment quotients over ℝ and ℂ

Mœglin–Waldspurger (1989), §I.8, printed p. 633: for discrete series blocks, the induced
segment quotients `I(J, t)` are realized as images of a family of normalized intertwining
operators holomorphic at every `t`. The proof applies the reduction from tempered holomorphy
to the tempered holomorphy theorem.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.8 realization for discrete series, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
theorem discreteSeriesSegmentRealization : DiscreteSeriesSegmentRealizationStatement :=
  discreteSeriesSegmentRealizationReduction temperedHolomorphy

end Langlands.NormalizedIntertwining.Archimedean
