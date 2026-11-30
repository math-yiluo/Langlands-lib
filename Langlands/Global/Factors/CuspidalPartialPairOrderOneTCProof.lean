import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingTCProof
import Langlands.Global.Factors.CuspidalPartialPairOrderOneReduction

/-! # The exact partial pair order at one over totally complex fields -/

universe u uQ

namespace Langlands.Global

/-- The completed pole profiles and boundary nonvanishing at a totally complex
field supply the fieldwise order-one comparison. -/
theorem cuspidalPartialPairOrderOneTC :
    CuspidalPartialPairOrderOneTCStatement.{u, uQ} := by
  intro F _ _ _ _
  exact cuspidalPartialPairOrderOneAt_of_pairPole F
    (cuspidalPairPoleAt_of_TC CuspidalPairPoles.cuspidalPairPoleTC F)
    (cuspidalPairBoundaryNonvanishingTC F)

end Langlands.Global
