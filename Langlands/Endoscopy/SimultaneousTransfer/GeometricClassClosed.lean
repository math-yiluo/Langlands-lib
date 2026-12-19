import Langlands.Endoscopy.SimultaneousTransfer.GeometricClassClosedReduction
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosed

/-! # Closedness of rational points of semisimple geometric twisted classes

Proof of `GeometricClassClosedStatement`: over a nonarchimedean local field `F` of
characteristic zero, the `F`-rational points of the geometric twisted class of a twisted
semisimple point form a closed subset of `G(F)`. The statement follows from the reduction
`geometricClassClosed_of_twistedClassZariskiClosed` (base change to the algebraic closure and
pull-back of a Zariski-closed set) together with `twistedClassZariskiClosed` (Zariski closedness
of quasi-semisimple twisted classes over an algebraically closed field of characteristic zero).
-/

universe u

namespace Langlands.Endoscopy.SimultaneousTransfer

/-- The `F`-rational points of the geometric twisted class of a semisimple element are closed
in `G(F)`. -/
theorem geometricClassClosed : GeometricClassClosedStatement.{u} :=
  geometricClassClosed_of_twistedClassZariskiClosed twistedClassZariskiClosed

end Langlands.Endoscopy.SimultaneousTransfer
