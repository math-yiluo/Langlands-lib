import Langlands.Correspondence.Laumon.AdicNearbyVanishingStalkReduction
import Langlands.Correspondence.Laumon.FiniteVanishingStalkRamification
import Langlands.Correspondence.Laumon.VanishingCyclesMapsProof

/-!
# Finite generation and continuous finite models of the adic nearby and vanishing stalks

The maps on the vanishing cycles of strict charts give the finite-level stalk theorem, and
the finite-level stalk theorem gives the adic stalk theorem.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- For a finite field `k` and a quasi-compact chart of `Spec (endRing k)` locally of finite
type, the integral nearby and vanishing stalks are finitely generated, the rational nearby
stalks have continuous finite models, and some compatible system on the vanishing cycles,
continuous at the finite levels, gives continuous finite models of the rational vanishing
stalks. -/
theorem adicNearbyVanishingStalk : AdicNearbyVanishingStalkStatement.{u} :=
  adicNearbyVanishingStalkReduction (finiteNearbyVanishingStalkActionFromMaps vanishingCyclesMaps)

end Langlands.Henniart.Laumon
