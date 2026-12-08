import Langlands.Global.AdelicSpectralWitnessProof
import Langlands.Global.AdelicWavePacketRapidDecaySiegelReduction
import Langlands.Global.AdelicWavePacketSiegelDecayProof
import Langlands.Global.AdelicSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicWavePacketTranslationReduction
import Langlands.Global.AdelicWavePacketConvolutionProof
import Langlands.Global.RightTranslationTestFunctionSeparationProof
import Langlands.Global.AdelicTemperedVanishingReduction
import Langlands.Global.AdelicWavePacketWeakConstantTermOrthogonalityProof
import Langlands.Global.AdelicTemperedWeakConstantTermVanishingProof

/-! # Completeness of wave packets of Eisenstein series

Proof of `Langlands.Global.WavePacketCompletenessStatement` (Delorme 2023, Theorem 7.9): a
square-integrable function on `G(F) \ G(𝔸)` orthogonal to every wave packet of Eisenstein series
vanishes almost everywhere. The proof applies `wavePacketCompleteness_of_reduction` to the
spectral witness theorem, rapid decay of wave packets, translation stability of their orthogonal
complement, and the vanishing of tempered forms orthogonal to all wave packets. -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Completeness of wave packets** (Delorme 2023, Theorem 7.9). -/
theorem wavePacketCompleteness : WavePacketCompletenessStatement := by
  have hRapidDecay : WavePacketRapidDecayStatement :=
    wavePacketRapidDecay_of_siegel wavePacketSiegelDecay siegelDominatedIntegrability
  have hTranslation : WavePacketOrthogonalTranslationStatement :=
    wavePacketOrthogonalTranslation_of_reduction wavePacketConvolution
      rightTranslationTestFunctionSeparation hRapidDecay
  have hVanishing : TemperedWavePacketVanishingStatement :=
    temperedWavePacketVanishing_of_weakConstantTerms wavePacketWeakConstantTermOrthogonality
      temperedWeakConstantTermVanishing
  exact wavePacketCompleteness_of_reduction spectralWitness hRapidDecay hTranslation hVanishing

end Langlands.Global
