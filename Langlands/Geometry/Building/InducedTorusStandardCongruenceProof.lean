import Langlands.Geometry.Building.InducedTorusStandardCongruenceStatement
import Langlands.Geometry.Building.TorusFiltration.InducedStandardShift

/-! # First congruence subgroups of standard models of induced tori: proof -/

universe u

namespace Langlands.Geometry.Building

/-- Kaletha–Prasad, Proposition B.3.6(3), over the maximal unramified field:
the first congruence subgroup of any smooth model of the standard point group
of an induced torus at depth `r` is the standard point group at depth `r + 1`. -/
theorem inducedTorusStandardCongruence : InducedTorusStandardCongruenceStatement.{u} := by
  intro F _ _ _ _ S _ hS r M hind hM hpoints
  exact inducedStandardCongruence F S hind r M hM hpoints

end Langlands.Geometry.Building
