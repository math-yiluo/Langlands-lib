import Langlands.Global.AdelicTemperedVanishingReduction
import Langlands.Global.AdelicTemperedWeakConstantTermVanishingProof
import Langlands.Global.AdelicWavePacketWeakConstantTermOrthogonalityProof

/-! # Vanishing of tempered automorphic forms orthogonal to the wave packets

Proof of `Langlands.Global.TemperedWavePacketVanishingStatement` (Delorme 2023, end of the proof
of Theorem 7.9) from the reduction `temperedWavePacketVanishing_of_weakConstantTerms`. -/

namespace Langlands.Global

/-- A tempered automorphic form orthogonal to every wave packet vanishes. -/
theorem temperedWavePacketVanishing :
    TemperedWavePacketVanishingStatement :=
  temperedWavePacketVanishing_of_weakConstantTerms
    wavePacketWeakConstantTermOrthogonality temperedWeakConstantTermVanishing

end Langlands.Global
