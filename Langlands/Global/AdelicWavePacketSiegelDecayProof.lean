import Langlands.Global.AdelicEisensteinConstantTermDecayProof
import Langlands.Global.AdelicEisensteinConstantTermWeakApproximationProof
import Langlands.Global.AdelicEisensteinImaginaryJointContinuityReduction
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicEisensteinUniformTemperednessProof
import Langlands.Global.AdelicEisensteinWeakConstantTermApproximationReduction
import Langlands.Global.AdelicSiegelChamberHeightComparisonProof
import Langlands.Global.AdelicStandardParabolicConeHeightProof
import Langlands.Global.AdelicWavePacketChamberDecayReduction

/-! # Siegel-set decay of wave packets of Eisenstein series

`wavePacketSiegelDecay` proves `WavePacketSiegelDecayStatement` (Delorme 2023, (5.2) in the
proof of Proposition 5.4). It combines the weak constant-term approximation on cones, uniform
temperedness, the two chamber height bounds and the jointly continuous root-hyperplane form of
the continuation of Eisenstein series. -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Siegel-set decay of wave packets of Eisenstein series** (Delorme 2023, (5.2) in the proof
of Proposition 5.4). Every wave packet `Θ` of Eisenstein series with smooth compactly supported
coefficients on the unitary axis is continuous and left `G(F)`-invariant, and on each Siegel
domain satisfies `‖Θ(x)‖ ≤ B · siegelModulus(a)^{1/2} / adelicLogHeight(x)^n` for every `n`. -/
theorem wavePacketSiegelDecay : WavePacketSiegelDecayStatement :=
  wavePacketSiegelDecay_of_jointRootHyperplane eisensteinJointRootHyperplane.{0}
    (wavePacketChamberDecayReduction
      (eisensteinWeakConstantTermApproximationReduction eisensteinConstantTermDecay
        eisensteinConstantTermWeakApproximation)
      eisensteinUniformTemperedness ⟨standardParabolicConeHeight, siegelChamberHeightComparison⟩)

end Langlands.Global
