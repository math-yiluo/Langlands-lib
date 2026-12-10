import Langlands.RingTheory.TwistedTraceNaturalityStatement
import Langlands.RingTheory.TwistedHattoriStallingsTrace.ExtensionOfScalars

/-!
# Proof: naturality of the twisted trace under extension of scalars

`Langlands.twistedTraceNaturality` proves `Langlands.TwistedTraceNaturalityStatement`.
-/

namespace Langlands

universe u v u' w'

/-- Naturality of the twisted trace under extension of scalars. -/
theorem twistedTraceNaturality : TwistedTraceNaturalityStatement.{u, v, u', w'} := by
  refine ⟨?_, ?_, ?_⟩
  · intro B _ B' _ u P _ _ _ _ Q _ _ ι hι
    exact hι.finite_projective
  · intro B _ θ B' _ θ' u hu P _ _ _ _ Q _ _ ι hι φ
    exact hι.existsUnique_semilinear hu φ
  · intro B _ θ B' _ θ' u hu P _ _ _ _ Q _ _ _ _ ι hι φ φ' hφ'
    exact twistedTrace_eq_map_of_isExtensionOfScalars hι hu φ φ' hφ'

end Langlands
