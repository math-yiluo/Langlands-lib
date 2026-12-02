import Langlands.Global.Arithmetic.HarrisProposition48DescentPairPoleReduction
import Langlands.Global.Factors.CuspidalSelfPairLogLimitProof
import Langlands.Global.Factors.CyclicBaseChangeTwistSumPairLogLimitProof
import Langlands.Global.Factors.WeakInductionPairLogLimitProof

/-!
# The equality of the twisting exponents in the descent step of Proposition 4.8

Henniart (2001), §5.10: in the descent step of Harris's Proposition 4.8 with multiplicity, all
`a` twisting exponents agree. Proof of `Langlands.Global.Harris.Proposition48DescentPairPoleStatement`
from `proposition48DescentPairPoleReduction` and the three limits of pair logarithmic series
`cuspidalSelfPairLogLimit`, `cyclicBaseChangeTwistSumPairLogLimit` and
`WeakInductionPairLog.weakInductionTwistedPairLogLimit`.
-/

set_option autoImplicit false

universe uF uV

namespace Langlands.Global.Harris

/-- Proof of `Proposition48DescentPairPoleStatement` (Henniart 2001, §5.10). -/
theorem proposition48DescentPairPole : Proposition48DescentPairPoleStatement.{uF, uV} :=
  proposition48DescentPairPoleReduction cuspidalSelfPairLogLimit.{0, uV}
    cyclicBaseChangeTwistSumPairLogLimit.{0, 0, uV, uV}
    WeakInductionPairLog.weakInductionTwistedPairLogLimit.{0, 0}

end Langlands.Global.Harris
