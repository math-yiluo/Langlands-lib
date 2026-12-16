import Langlands.Endoscopy.CentralPullbackStatement
import Langlands.Endoscopy.CentralPullbackCoordinates
import Langlands.Endoscopy.CentralPullbackAction
import Langlands.Endoscopy.CentralPullbackChange
import Langlands.Endoscopy.CentralPullbackTrivial

/-! # Rational pullback modulo a central subgroup -/

namespace Langlands.Endoscopy.RationalPullback.Central

universe u

/-- Section coordinates for the unitary pullback, their change under a new
section and the comparison with the rational quotient for trivial `A`. -/
theorem centralPullback : CentralPullbackStatement.{u} :=
  ⟨coordinates, unitaryAction, changeSection, trivialCenter⟩

end Langlands.Endoscopy.RationalPullback.Central
