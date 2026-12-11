import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralStatement

/-!
# The invariant integral on a compact Cartan subgroup as a constant family

The regularity theorem `CompactCartanInvariantIntegralStatement` for a single Schwartz function
is the case of a constant family in its parametric form
`ParametricCompactCartanInvariantIntegralStatement`, with the same seminorm bounds.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **The constant-family case** (Wallach 1988, Theorem 7.4.6, printed p. 247): the parametric
form `ParametricCompactCartanInvariantIntegralStatement` of Harish-Chandra's regularity theorem on
a compact Cartan subgroup implies its form `CompactCartanInvariantIntegralStatement` for a single
Schwartz function, with the same seminorm bounds. -/
def CompactCartanInvariantIntegralOfParametricStatement : Prop :=
  ParametricCompactCartanInvariantIntegralStatement.{u, v} →
    CompactCartanInvariantIntegralStatement.{u, v}

end Langlands.RealReductive
