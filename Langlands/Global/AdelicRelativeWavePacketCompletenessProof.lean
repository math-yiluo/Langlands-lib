import Langlands.Global.AdelicWavePacketCompletenessProof
import Langlands.Global.AdelicTemperedWavePacketVanishingProof
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyProof
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyReduction
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicEisensteinTruncationImaginaryInputs
import Langlands.Global.AdelicInducedConvolutionCenterProof
import Langlands.Global.AdelicInducedConvolutionFiniteSpanReduction
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicLocalWavePacketProof
import Langlands.Global.AdelicRelativeWavePacketCompletenessComposition
import Langlands.Global.AdelicSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicSpectralWitnessProof
import Langlands.Global.AdelicTemperedVanishingReduction
import Langlands.Global.AdelicTemperedWeakConstantTermVanishingProof
import Langlands.Global.AdelicWavePacketCompletenessReduction
import Langlands.Global.AdelicWavePacketConvolutionReduction
import Langlands.Global.AdelicWavePacketRapidDecaySiegelReduction
import Langlands.Global.AdelicWavePacketTranslationReduction
import Langlands.Global.AdelicWavePacketWeakConstantTermOrthogonalityProof
import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.InducedInnerProductSesquilinearProof
import Langlands.Global.LocalWavePacketNormBoundProof
import Langlands.Global.RightTranslationTestFunctionSeparationProof

/-! # Completeness of wave packets (Delorme 2023, Theorem 7.9)

`relativeWavePacketCompleteness` proves `RelativeWavePacketCompletenessStatement`: a function in
`L²([G])` orthogonal to every square-integrable wave packet of every presented standard parabolic
vanishes almost everywhere. It combines full wave-packet completeness with rapid decay on the adelic quotient. The module also derives the stability of the orthogonal complement under right translation. -/

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- Rapid decay of wave packets on `G(F) \ G(𝔸)` (Delorme 2023, Proposition 5.4), from their
decay on Siegel sets and Siegel dominated integrability. -/
theorem wavePacketRapidDecay : WavePacketRapidDecayStatement :=
  wavePacketRapidDecay_of_siegel (eisensteinTruncationImaginaryInputs localWavePacketInnerProduct).2.2
    siegelDominatedIntegrability

/-- The orthogonal complement of the wave packets is stable under right translation (Delorme
2023, Theorem 6.1 and Lemma 6.2). -/
theorem wavePacketOrthogonalTranslation : WavePacketOrthogonalTranslationStatement :=
  wavePacketOrthogonalTranslation_of_reduction
    (wavePacketConvolutionReduction eisensteinMeromorphicContinuation.{0}
      eisensteinImaginaryAxisHolomorphy
      (inducedConvolutionFiniteSpanReduction inducedConvolutionUniformCenterIdeal
        parabolicHarishChandraFiniteness.{0}))
    rightTranslationTestFunctionSeparation wavePacketRapidDecay

/-- Completeness of the square-integrable wave packets of the presented standard parabolics on
`[G]` (Delorme 2023, Theorem 7.9; Arthur 2005, Theorem 7.2(b)). -/
theorem relativeWavePacketCompleteness : RelativeWavePacketCompletenessStatement :=
  relativeWavePacketCompleteness_of_full wavePacketCompleteness wavePacketRapidDecay

end Langlands.Global
