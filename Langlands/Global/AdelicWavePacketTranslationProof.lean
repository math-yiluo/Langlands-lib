import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicIntertwiningContinuationProof
import Langlands.Global.AdelicIntertwiningDifferenceProof
import Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly
import Langlands.Global.AdelicIntertwiningInvertedRootIntegrabilityProof
import Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction
import Langlands.Global.AdelicLeviCenterTransferProof
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof
import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction
import Langlands.Global.AdelicWavePacketTranslationContinuationReduction
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.LocalWavePacketStandardLimitProof
import Langlands.Global.LocalWavePacketStandardReductionProof

/-! # L² approximation of translated symmetric wave packets

This module proves `WavePacketTranslationStatement` without hypotheses by applying
`wavePacketTranslationContinuationReduction` to the Levi restriction center transfer, the
Eisenstein constant-term difference, continuation of the tested intertwining terms with poles
along the inverted roots, and the local inner product formula for wave packets obtained from the
uniform form of Lapid's Proposition 1. -/

set_option autoImplicit false

namespace Langlands.Global

/-- For a connected reductive group over a number field, with the supplied presented parabolics,
maximal Iwasawa compact, Haar measures, spectral coordinates, weights and Weyl parameter maps:
for every supplied family of imaginary intertwining operators, smooth compact family in its
symmetric space, admissible Eisenstein continuations, point `y` of `G(𝔸)` and `ε > 0`, some
smooth compact family in the same symmetric space with admissible continuations has a weighted
packet sum within `ε` in `L²` of the right translate by `y` on `G(F) \ G(𝔸)`. -/
theorem wavePacketTranslation : WavePacketTranslationStatement :=
  wavePacketTranslationContinuationReduction
    leviRestrictionCenterTransfer.{0}
    intertwiningConstantTermDifference
    (intertwiningInvertedRootTubeReduction
      (intertwiningInvertedRootExpansion_of_inputs intertwiningMeromorphicContinuation.{0}
        intertwiningCocycle.{0})
      intertwiningInvertedRootIntegrability.{0})
    (fun hPointwise hJoint hSquare => Or.inr
      (localWavePacketInnerProduct_of_standardInputs
        (localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics
          localTruncatedEisensteinFamilyUniformAsymptotics)
        wavePacketMainTermLimit hPointwise hJoint hSquare truncatedWavePacketStandardization))

end Langlands.Global
