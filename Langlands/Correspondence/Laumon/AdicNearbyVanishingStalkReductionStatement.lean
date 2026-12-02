import Langlands.Correspondence.Laumon.NearbyCycleContinuity

/-!
# The adic nearby and vanishing stalks from the finite levels

The finite-level statement supplies the finite stalk properties and a system on the
vanishing cycles. The adic statement concludes finite generation at the integral level
and continuous finite models at the rational level.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The integral and rational stalk conclusions follow from the finite-level stalk assertion. -/
def AdicNearbyVanishingStalkReductionStatement : Prop :=
  FiniteNearbyVanishingStalkActionStatement.{u} → AdicNearbyVanishingStalkStatement.{u}

end Langlands.Henniart.Laumon
