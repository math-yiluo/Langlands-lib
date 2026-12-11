import Langlands.Geometry.LambdaAdicCanonicalStalk
import Langlands.Geometry.LambdaAdicAmbientPullbackCoherence

/-! # The geometric stalk comparison for canonical λ-adic realization data -/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

/-- Realization data with canonical pullbacks over an algebraic closure of a finite field admit a
geometric stalk comparison. -/
theorem canonicalStalkComparison : CanonicalStalkComparisonStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hchar hk P D hD
  have : Fact (ringChar Ω).Prime := ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  have : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hk⟩
  have hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, hchar, ringChar.Nat.cast_ringChar]
  exact ⟨stalkComparisonOfIntegralLevel P (integralLevelComparison_respectsComposition P) hℓ D hD⟩

end Langlands.Geometry.LambdaAdicRealization
