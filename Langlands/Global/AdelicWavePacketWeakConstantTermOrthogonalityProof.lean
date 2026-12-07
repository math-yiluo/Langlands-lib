import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinTemperedTruncationEstimateProof
import Langlands.Global.AdelicEisensteinTruncationImaginaryInputs
import Langlands.Global.AdelicLocalWavePacketProof
import Langlands.Global.AdelicProperEisensteinNormOneOrthogonalityProof
import Langlands.Global.AdelicProperTargetBruhatOrthogonality
import Langlands.Global.AdelicSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicWavePacketRapidDecaySiegelReduction
import Langlands.Global.AdelicWeakConstantTermComponentPairingIntegrableProof
import Langlands.Global.LocalWavePacketMainTermLimitProof

/-! # Weak constant terms of forms orthogonal to all wave packets (Delorme 2023, Lemma 7.11)

`wavePacketWeakConstantTermOrthogonality` proves `WavePacketWeakConstantTermOrthogonalityStatement`
by supplying every premise of the Bruhat assembly `wavePacketWeakConstantTermOrthogonality_of_bruhat`
from Library theorems. -/

set_option autoImplicit false

namespace Langlands.Global

/-- Delorme, *On the spectral theorem of Langlands* (2023), §§4–7, Theorem 7.1 to Lemma 7.11, in the
Library's formulation `WavePacketWeakConstantTermOrthogonalityStatement`. Let `Φ` be a
logarithmically square-integrable automorphic form whose pairing with every wave packet vanishes.
Then every weak constant term `ψ` of `Φ` along a standard parabolic `P = MN` satisfies the
condition defining `𝒜^{temp,c}_P(G)`: for every square-integrable inducing form `φ` of `P` and
every `x` in the positive split component `𝔄_P`, the integral
`∫_K ∫_{M(F) \ M(𝔸)^1} φ(x m k) conj ψ(x m k) dm dk` converges absolutely and vanishes.

The local inner product formula for wave packets gives the weak Bruhat constant-term formula,
continuation of Eisenstein series with holomorphy on the imaginary axis, and Siegel decay of wave
packets. Siegel decay and Siegel dominated integrability give rapid decay. The remaining premises
of the Bruhat assembly are the meromorphic continuation, the integrability of weak component
pairings, the characteristic-to-regularized truncation estimate (Theorem 7.1), the finite
square-integrable intertwining expansion and the norm-one form of (4.6). -/
theorem wavePacketWeakConstantTermOrthogonality : WavePacketWeakConstantTermOrthogonalityStatement := by
  obtain ⟨hWeakBruhat, hContinuation, hSiegelDecay⟩ :=
    eisensteinTruncationImaginaryInputs localWavePacketInnerProduct
  exact wavePacketWeakConstantTermOrthogonality_of_bruhat eisensteinMeromorphicContinuation.{0}
    hContinuation (wavePacketRapidDecay_of_siegel hSiegelDecay siegelDominatedIntegrability)
    weakConstantTermComponentPairingIntegrable eisensteinTemperedTruncationEstimate hWeakBruhat
    intertwiningSquareIntegrableExpansion properEisensteinNormOneOrthogonality

end Langlands.Global
