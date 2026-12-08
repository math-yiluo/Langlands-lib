import Langlands.Global.AdelicSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicWavePacketSiegelDecayProof

/-! # Rapid decay of wave packets of Eisenstein series

`delormeWavePacketRapidDecay` proves `WavePacketRapidDecayStatement` (Delorme 2023,
Proposition 5.4 with (2.10)): for every wave packet `Θ` of Eisenstein series on `G(F)\G(𝔸)`
and every `m`, `Θ σ_{[G]}^m` is square integrable on `G(F)\G(𝔸)` for the quotient of Haar
measure on `G(𝔸)` by counting measure on `G(F)`. It applies the reduction
`wavePacketRapidDecay_of_siegel` to the Siegel-set decay `wavePacketSiegelDecay` and the
Siegel-dominated integrability `siegelDominatedIntegrability`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Wave packets of Eisenstein series are rapidly decreasing** (Delorme 2023,
Proposition 5.4 with (2.10)). For every wave packet `Θ` in the sense of `IsWavePacket` and every
`m : ℕ`, the function `y ↦ Θ(y.out) · σ_{[G]}(y)^m` lies in `L²(G(F)\G(𝔸))`. -/
theorem delormeWavePacketRapidDecay : WavePacketRapidDecayStatement :=
  wavePacketRapidDecay_of_siegel wavePacketSiegelDecay siegelDominatedIntegrability

end Langlands.Global
