import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction
import Langlands.Endoscopy.SimultaneousTransfer.GeometricClassClosedReduction
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosed
import Langlands.Endoscopy.SimultaneousTransfer.RationalClassOpen

/-! # Properness of semisimple twisted orbits over a local field

Proof of `SemisimpleOrbitProperStatement` (Mœglin–Waldspurger, vol. 1, I.4.11(i)): the
reduction `semisimpleOrbitProper_of_geometricClass` applied to the closedness of the rational
points of a semisimple geometric twisted class and the relative openness of a rational twisted
class in them.
-/

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u

/-- Mœglin–Waldspurger I.4.11(i): for a twisted semisimple rational point with a semisimple
model, the twisted orbit map `H\G(F) → G(F)`, `Hx ↦ x⁻¹ p θ(x)`, is proper. -/
theorem semisimpleOrbitProper : SemisimpleOrbitProperStatement.{u} :=
  semisimpleOrbitProper_of_geometricClass
    (geometricClassClosed_of_twistedClassZariskiClosed twistedClassZariskiClosed)
    rationalClassOpen

end Langlands.Endoscopy.SimultaneousTransfer
