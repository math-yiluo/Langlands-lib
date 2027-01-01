import Langlands.Geometry.Perverse.EnoughPunctures

/-! # Both arithmetic weight bounds pass to perverse subobjects and quotients -/

universe u

namespace Langlands.Geometry.Perverse

/-- Arithmetic weights in the middle perverse heart are stable under
subobjects and quotients at every real threshold. -/
theorem weightSubquotients : WeightSubquotientsStatement.{u} := by
  apply WeightAmplification.weightSubquotients_of_punctures
  intro k _ _ ℓ _ _ ψ _
  exact WeightAmplification.enoughPunctures ψ

end Langlands.Geometry.Perverse
