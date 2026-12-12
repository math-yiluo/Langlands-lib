import Langlands.Representation.RealReductive.InvariantIntegralExtensionReductionStatement
import Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralWallExtension

/-!
# The smooth extension of the invariant integral from its inputs

When the orbital integrals of higher split rank vanish, the invariant integral extends smoothly
across all walls (`InvariantIntegralExtensionStatement`, Wallach 1988, 7.4.10, printed
pp. 249–250; Bouaziz 1994, 3.3.1). This follows from the regularity of the invariant integral,
obtained from its inputs by `invariantIntegralRegularityReduction`, and the jump relation
across the walls of the real roots, by `invariantIntegralExtension_of_regularity_of_jumpRelation`.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **The smooth extension of the invariant integral from its inputs** (Wallach 1988, 7.4.10;
Bouaziz 1994, 3.3.1). -/
theorem invariantIntegralExtensionReduction :
    InvariantIntegralExtensionReductionStatement.{u, v} :=
  fun h0 h1 h1' h2i h2ii h3 =>
    RealReductiveGroup.invariantIntegralExtension_of_regularity_of_jumpRelation
      (invariantIntegralRegularityReduction h0 h1 h1' h2i h2ii) h3

end Langlands.RealReductive
