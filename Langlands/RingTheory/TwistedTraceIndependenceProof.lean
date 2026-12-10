import Langlands.RingTheory.TwistedTraceIndependenceStatement
import Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily

/-!
# Proof: the twisted Hattori–Stallings trace does not depend on the dual family

`Langlands.twistedTraceIndependence` proves `Langlands.TwistedTraceIndependenceStatement`; it is
`Langlands.twistedTraceOfFamily_eq_twistedTrace`.
-/

namespace Langlands

universe u v w

/-- For every finite dual family `(x_i, f_i)` of a finitely generated projective `P`, the class
of `Σ_i f_i(φ(x_i))` in `B_θ` is the twisted trace `tr_θ(φ)`. -/
theorem twistedTraceIndependence : TwistedTraceIndependenceStatement.{u, v, w} :=
  fun _ _ _ _ _ _ _ _ φ _ _ _ _ hx => twistedTraceOfFamily_eq_twistedTrace hx φ

end Langlands
