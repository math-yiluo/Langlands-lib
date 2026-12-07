import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyReduction
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicInducedConvolutionFiniteSpanProof
import Langlands.Global.AdelicInducedInnerProductGramProof
import Langlands.Global.AdelicLocalWavePacketProof
import Langlands.Global.AdelicWavePacketConvolutionReduction
import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.InducedInnerProductSesquilinearProof
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.LocalWavePacketNormBoundReduction

/-! # Convolution stability of wave packets

`wavePacketConvolution` proves `WavePacketConvolutionStatement`: every wave packet is left
`G(F)`-invariant, and its right convolution by a left-finite test function is again a wave
packet. It applies the reduction `wavePacketConvolutionReduction` to three Library theorems: the
meromorphic continuation of Eisenstein series (`eisensteinMeromorphicContinuation`), Lapid's
Proposition 6 on holomorphy on the imaginary axis, and the finite-span property of the operators
`I(λ, φ)` (`inducedConvolutionFiniteSpan`). Proposition 6 is obtained from Lapid's Proposition 2
for smooth wave packets (`localWavePacketInnerProduct`) through the bound of Lapid's Lemma 10. -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Convolution stability of wave packets.** Every wave packet `Θ` of
`WavePacketCompletenessStatement` satisfies `Θ(γ g) = Θ(g)` for `γ ∈ G(F)`, and for every
continuous, compactly supported, left `K_∞`-finite function `φ` invariant under left translation
by an open subgroup of `G(𝔸_f)`, the function `x ↦ ∫_{G(𝔸)} φ(h) Θ(x h) dh` is again a wave
packet. -/
theorem wavePacketConvolution : WavePacketConvolutionStatement :=
  wavePacketConvolutionReduction eisensteinMeromorphicContinuation
    (eisensteinImaginaryAxisHolomorphyReduction eisensteinJointRootHyperplane
      (boundedWavePacketNormBound_of_local
        (localWavePacketNormBoundReduction localWavePacketInnerProduct
          intertwiningSquareIntegrableExpansion intertwiningImaginaryUnitarity
          inducedInnerProductGram)
        inducedInnerProductSesquilinear)
      iwasawaCompatibleMeasureExistence)
    inducedConvolutionFiniteSpan

end Langlands.Global
