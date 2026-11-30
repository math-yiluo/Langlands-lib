import Langlands.Global.Factors.CuspidalPairEisensteinJointContinuationReduction
import Langlands.Global.Factors.CuspidalPairSquareIntegrableTwistProof

/-! # Joint continuation of the cuspidal-pair Eisenstein series from the general statements -/

namespace Langlands.Global.CuspidalPairEisenstein

/-- General meromorphic continuation, joint root-hyperplane clearing, and imaginary-axis
holomorphy imply joint continuation of the cuspidal-pair Eisenstein series for `F : Type`. -/
def CuspidalPairEisensteinJointContinuationFromGeneralStatements : Prop :=
  EisensteinMeromorphicContinuationStatement.{0} →
    EisensteinJointRootHyperplaneStatement.{0} →
    EisensteinImaginaryAxisHolomorphyStatement →
    CuspidalPairEisensteinJointContinuationStatement.{0}

theorem cuspidalPairEisensteinJointContinuationFromGeneral :
    CuspidalPairEisensteinJointContinuationFromGeneralStatements :=
  fun hMero hJoint hHolo =>
    cuspidalPairEisensteinJointContinuationReduction hMero hJoint hHolo
      cuspidalPairSquareIntegrableTwist

end Langlands.Global.CuspidalPairEisenstein
