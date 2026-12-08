import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyProof
import Langlands.Global.Factors.CuspidalPairEisensteinJointContinuationFromGeneralStatements
import Langlands.Global.Factors.CuspidalPairEisensteinJointContinuationUniverseZeroStatement

/-! # Joint continuation and imaginary-axis holomorphy of cuspidal-pair Eisenstein series -/

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

/-- The cuspidal-pair Eisenstein sum over a number field in `Type` has a meromorphic
continuation with jointly continuous local pole clearing and holomorphy on `Re s = 0`. -/
theorem cuspidalPairEisensteinJointContinuationUniverseZero :
    CuspidalPairEisensteinJointContinuationUniverseZeroStatement :=
  cuspidalPairEisensteinJointContinuationFromGeneral
    eisensteinMeromorphicContinuation.{0} eisensteinJointRootHyperplane.{0}
    eisensteinImaginaryAxisHolomorphy

end Langlands.Global.CuspidalPairEisenstein
