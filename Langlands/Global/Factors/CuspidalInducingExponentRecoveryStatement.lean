import Langlands.Global.Factors.CuspidalPairPoleStatement
import Langlands.Automorphic.HeckeTwist.OperatorTwist
import Langlands.Global.HeckeNormPower

/-! # Recovery of the split-centre inducing exponents -/

set_option autoImplicit false

universe u

namespace Langlands.Global

open Automorphic (CuspidalOperatorRealization PositiveRankCuspidalClass)
open CuspidalPairPoles (IsTrivialOnSplitCentre)

/-- Recover the two pieces of the cuspidal inducing datum of Getz–Hahn Theorem 10.7.2
from the full cuspidal class matched in the Jacquet–Shalika formulation. -/
def CuspidalInducingExponentRecoveryStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r s : ℕ) (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F s)
    (z z' : ℂ),
    IsTrivialOnSplitCentre T → IsTrivialOnSplitCentre T' →
    PositiveRankCuspidalClass.ofFixedRank (T.heckeDeterminantTwist (HeckeCharacter.normPower F z)).isoClass =
      PositiveRankCuspidalClass.ofFixedRank (T'.heckeDeterminantTwist (HeckeCharacter.normPower F z')).isoClass →
    z = z' ∧
      PositiveRankCuspidalClass.ofFixedRank T.isoClass =
        PositiveRankCuspidalClass.ofFixedRank T'.isoClass

end Langlands.Global
