import Langlands.RingTheory.TwistedTraceCommutationStatement
import Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily

/-!
# Proof: the trace property of the twisted Hattori–Stallings trace

`Langlands.twistedTraceCommutation` proves `Langlands.TwistedTraceCommutationStatement`; it is
`Langlands.twistedTrace_comp_comm`.
-/

namespace Langlands

universe u v w

/-- `tr_θ(g ∘ f) = tr_θ(f ∘ g)` for `B`-linear `f : P → Q` and `θ`-semilinear `g : Q → P`. -/
theorem twistedTraceCommutation : TwistedTraceCommutationStatement.{u, v, w} := by
  intro B _ θ P _ _ _ _ Q _ _ _ _ f g
  exact twistedTrace_comp_comm f g

end Langlands
