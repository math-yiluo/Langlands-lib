import Langlands.Geometry.LambdaAdicComparisonInputs

/-!
# Assembling the λ-adic comparison from its inputs
-/

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

/-- The λ-adic comparison follows from the separate inputs: the realization data and the
cohomology and stalk comparisons come from `CoherentComparisonStatement`, and the remaining
properties of `ComparisonData` are the canonical inputs. -/
theorem lambdaAdicComparisonReduction :
    LambdaAdicComparisonReductionStatement.{u, wX, wY, wR} := by
  intro h₁ h₂ h₃ hneg hoff hfd hez hcore k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ₀ hℓ P
  let : Fact (ringChar Ω).Prime :=
    ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  let : Fact (ringChar Ω ≠ ℓ) :=
    ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  obtain ⟨D, ⟨C⟩⟩ := hcore k Ω 𝒪 K ℓ hℓ₀ hℓ P (h₁ 𝒪) (h₂ k Ω 𝒪 K ℓ hℓ₀ hℓ P)
    (h₃ k Ω 𝒪 K ℓ hℓ₀ hℓ P)
  exact ⟨{ realization := D
           cohomologyIso := C.cohomologyIso
           cohomologyNegative := hneg k Ω 𝒪 K ℓ hℓ₀ hℓ P D.bounded
           finiteDimensional := hfd k Ω 𝒪 K ℓ hℓ₀ hℓ
           eventuallyZero := hez k Ω 𝒪 K ℓ hℓ₀ hℓ
           cohomologyPullback := C.cohomologyPullback
           cohomologyEndomorphism := C.cohomologyEndomorphism
           cohomologyTrace := C.cohomologyTrace
           stalkIso := C.stalkIso
           stalkOffZero := hoff k Ω 𝒪 K ℓ hℓ₀ hℓ P D.bounded
           stalkPullback := C.stalkPullback }⟩

end Langlands.Geometry.LambdaAdicRealization
