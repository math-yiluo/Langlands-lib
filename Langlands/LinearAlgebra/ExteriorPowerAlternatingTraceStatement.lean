import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Trace

/-! # The determinant and the alternating exterior-power trace -/

open scoped BigOperators

namespace Langlands.LinearAlgebra

universe u v

/-- The determinant of `1 - A` is the alternating sum of the traces of the exterior powers
of `A`, including the zeroth exterior power. -/
def ExteriorPowerAlternatingTraceStatement : Prop :=
  ∀ (𝕜 : Type u) [Field 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    (A : Module.End 𝕜 E),
    LinearMap.det (1 - A) = ∑ q ∈ Finset.range (Module.finrank 𝕜 E + 1),
      (-1 : 𝕜) ^ q * LinearMap.trace 𝕜 (⋀[𝕜]^q E) (exteriorPower.map q A)

end Langlands.LinearAlgebra
