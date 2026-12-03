import Langlands.Correspondence.Laumon.NearbyCycleContinuity
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement

/-!
# Finite nearby and vanishing stalks from maps on vanishing cycles

The functorial, equivariant and coefficient-compatible maps on the vanishing cycles over the
separable generic closure suffice for finiteness and continuity at finite levels.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- In the same universe `u`, `VanishingCyclesMapsStatement` implies
`FiniteNearbyVanishingStalkActionStatement`. -/
def FiniteNearbyVanishingStalkActionFromMapsStatement : Prop :=
  VanishingCyclesMapsStatement.{u} → FiniteNearbyVanishingStalkActionStatement.{u}

end Langlands.Henniart.Laumon
