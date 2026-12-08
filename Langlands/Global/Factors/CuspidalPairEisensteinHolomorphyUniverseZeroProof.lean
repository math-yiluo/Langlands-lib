import Langlands.Global.Factors.CuspidalPairEisensteinHolomorphyUniverseZeroStatement
import Langlands.Global.Factors.CuspidalPairEisensteinHolomorphyReduction
import Langlands.Global.Factors.CuspidalPairEisensteinJointContinuationUniverseZeroProof

/-! # Continuation and imaginary-axis holomorphy of the cuspidal-pair Eisenstein coefficient -/

set_option autoImplicit false

namespace Langlands.Global

open CuspidalPairEisenstein

/-- The generic coefficient of the cuspidal-pair Eisenstein series over a number
field in `Type` has a meromorphic continuation that is analytic on `Re s = 0`. -/
theorem cuspidalPairEisensteinHolomorphyUniverseZero :
    CuspidalPairEisensteinHolomorphyUniverseZeroStatement :=
  cuspidalPairEisensteinHolomorphyReduction.{0}
    cuspidalPairEisensteinJointContinuationUniverseZero

end Langlands.Global
