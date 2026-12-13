import Langlands.Representation.RealReductive.SemiregularOrbitalDescentStatement
import Langlands.Representation.RealReductive.RankOneOrbitalProfileStatement
import Langlands.Representation.RealReductive.SchwartzCompactApproximationStatement

/-! # Reduction of the invariant integral jump identity to rank-one profiles -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Simultaneous geometric descent and the rank-one integral profiles give the
jump for compactly supported tests. Regularity and compact approximation extend
it to Schwartz functions. -/
def InvariantIntegralJumpIdentityReductionStatement : Prop :=
  SemiregularOrbitalDescentStatement.{u,v} →
  RankOneOrbitalProfileStatement.{u} →
  InvariantIntegralRegularityStatement.{u,v} →
  SchwartzCompactApproximationStatement.{u,v} →
  InvariantIntegralJumpIdentityStatement.{u,v}

end Langlands.RealReductive
