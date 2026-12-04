import Langlands.Correspondence.Laumon.InfiniteChartLisseVanishingProof
import Langlands.Correspondence.Laumon.TameInfinityIsolation

/-!
# Nearby-stalk vanishing at the pair of tame infinities

This file proves `TameFourierInfinityNearbyVanishingStatement` by applying
`tameFourierInfinityNearbyVanishingReduction` to vanishing at infinity over the lisse locus.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The nearby stalks of the tame Fourier kernel vanish at the pair of infinities: for the
generic direct image at the target origin and for the kernel at the source origin. -/
theorem tameFourierInfinityNearbyVanishing : TameFourierInfinityNearbyVanishingStatement.{u} :=
  tameFourierInfinityNearbyVanishingReduction infiniteFourierLisseVanishing

end Langlands.Henniart.Laumon
