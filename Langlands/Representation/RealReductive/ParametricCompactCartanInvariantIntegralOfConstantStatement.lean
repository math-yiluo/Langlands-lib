import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralStatement

/-!
# Parametric compact Cartan regularity from constant regularity

This proposition names the implication from compact Cartan invariant-integral
regularity for a single Schwartz function to regularity for smooth families.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Constant compact Cartan regularity implies the smooth-family form at the same universes. -/
def ParametricCompactCartanInvariantIntegralOfConstantStatement : Prop :=
  CompactCartanInvariantIntegralStatement.{u, v} →
    ParametricCompactCartanInvariantIntegralStatement.{u, v}

end Langlands.RealReductive
