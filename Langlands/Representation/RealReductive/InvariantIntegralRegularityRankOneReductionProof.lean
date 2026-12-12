import Langlands.Representation.RealReductive.InvariantIntegralRegularityRankOneReductionStatement
import Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionProof

/-!
# The regularity of the invariant integral in split rank at most one from its inputs

The split-rank-at-most-one form of the regularity of the invariant integral
(`InvariantIntegralRegularityRankOneStatement`) is the general regularity theorem, obtained from
its inputs by `invariantIntegralRegularityReduction`, restricted to groups of split rank at most
one.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **The regularity of the invariant integral in split rank at most one from its inputs**. -/
theorem invariantIntegralRegularityRankOneReduction :
    InvariantIntegralRegularityRankOneReductionStatement.{u, v} :=
  fun h0 h1 h1' h2i h2ii 𝔸 _ _ _ _ _ G _ _ _ R hR _ =>
    invariantIntegralRegularityReduction h0 h1 h1' h2i h2ii 𝔸 G R hR

end Langlands.RealReductive
