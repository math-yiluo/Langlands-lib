import Langlands.RingTheory.TwistedTraceAdditivityStatement
import Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily

/-!
# Proof: additivity of the twisted Hattori–Stallings trace

`Langlands.twistedTraceAdditivity` proves `Langlands.TwistedTraceAdditivityStatement`.
-/

namespace Langlands

universe u v w

/-- Additivity of the twisted trace: in `φ`, over `P₁ × P₂`, and under multiplication by a
central element. -/
theorem twistedTraceAdditivity : TwistedTraceAdditivityStatement.{u, v, w} := by
  refine ⟨?_, ?_, ?_⟩
  · intro B _ θ P _ _ _ _ φ ψ
    exact twistedTrace_add φ ψ
  · intro B _ θ P₁ _ _ _ _ P₂ _ _ _ _ φ₁ φ₂ φ hφ
    exact twistedTrace_prod φ₁ φ₂ φ hφ
  · intro B _ θ P _ _ _ _ z hz φ ψ h
    exact twistedTrace_eq_centralMul z hz φ ψ h

end Langlands
