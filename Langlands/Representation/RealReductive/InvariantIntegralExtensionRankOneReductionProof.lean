import Langlands.Representation.RealReductive.InvariantIntegralExtensionRankOneReductionStatement
import Langlands.Representation.RealReductive.InvariantIntegralExtensionReductionProof

/-!
# The smooth extension of the invariant integral in split rank at most one from its inputs

The split-rank-at-most-one form of the smooth extension of the invariant integral
(`InvariantIntegralExtensionRankOneStatement`) is the general extension theorem, obtained from
its inputs by `invariantIntegralExtensionReduction`, restricted to groups of split rank at most
one.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **The smooth extension of the invariant integral in split rank at most one from its
inputs**. -/
theorem invariantIntegralExtensionRankOneReduction :
    InvariantIntegralExtensionRankOneReductionStatement.{u, v} :=
  fun h0 h1 h1' h2i h2ii h3 𝔸 _ _ _ _ _ G _ _ _ R hR _ =>
    invariantIntegralExtensionReduction h0 h1 h1' h2i h2ii h3 𝔸 G R hR

end Langlands.RealReductive
