import Langlands.Correspondence.Laumon.AdicNearbyVanishingStalkReductionStatement
import Langlands.Correspondence.Laumon.RationalNearbyStalkReduction
import Langlands.Correspondence.Laumon.RationalVanishingStalkReduction

/-!
# The adic nearby and vanishing stalks from the finite levels

The integral and rational nearby-stalk reductions yield the first clause. The
system supplied by the finite-level statement gives the second clause by the
rational vanishing-stalk reduction for an arbitrary compatible system.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The finite-level stalk theorem implies the adic stalk theorem. -/
theorem adicNearbyVanishingStalkReduction : AdicNearbyVanishingStalkReductionStatement.{u} := by
  intro hF k _ _ X f _ _
  obtain ⟨S, hSystem, hFinite⟩ := (hF k X f).2
  exact ⟨fun ℓ _ hℓ x₀ hx₀ ↦
    ⟨integralNearbyVanishingStalkReduction hF k X f ℓ hℓ x₀ hx₀,
      rationalNearbyStalkReduction hF k X f ℓ hℓ x₀ hx₀⟩,
    ⟨S, hSystem, hFinite, rationalVanishingStalkReduction k X f S hSystem hFinite⟩⟩

end Langlands.Henniart.Laumon
