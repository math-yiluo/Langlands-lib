import Langlands.Global.LocalWavePacketStandardLimitProof
import Langlands.Global.LocalWavePacketStandardReductionProof
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicEisensteinPointwiseContinuationProof
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof

/-! # Lapid's Proposition 2 for smooth wave packets

`localWavePacketInnerProduct` proves `LocalWavePacketInnerProductStatement` (Lapid 2011,
Proposition 2, p.314, for wave packets in `W_P`; proof in §8, p.328). It applies the reduction
`localWavePacketInnerProduct_of_standardInputs` to six Library theorems: Lapid's Proposition 1
uniformly in the central parameter (`localTruncatedEisensteinFamilyUniformAsymptotics`, turned
into the inner-product form by `localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics`),
the limit of the main term (`wavePacketMainTermLimit`), the pointwise and the jointly continuous
root-hyperplane forms of the meromorphic continuation of Eisenstein series
(`eisensteinPointwiseContinuation`, `eisensteinJointRootHyperplane`), the finite expansions of
intertwined vectors in `A^2_Q` (`intertwiningSquareIntegrableExpansion`) and the transport from
standard to arbitrary presented parabolic subgroups (`truncatedWavePacketStandardization`). -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Lapid 2011, Proposition 2 (p.314), for wave packets in `W_P`.** For wave packets `Θ` and
`Θ'` whose coefficients are smooth, vanish outside compact sets of coordinates and are supported
where the continued Eisenstein series and the expansion coefficients of the intertwined vectors
are holomorphic, `Θ` and `Θ'` are square integrable on `G(F) \ G(𝔸)` and
`(Θ, Θ') = ∫ ∑ t, (M(w t, λ)φ(λ), φ'(w_t λ))_{P'} dλ`. -/
theorem localWavePacketInnerProduct : LocalWavePacketInnerProductStatement :=
  localWavePacketInnerProduct_of_standardInputs
    (localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics
      localTruncatedEisensteinFamilyUniformAsymptotics)
    wavePacketMainTermLimit eisensteinPointwiseContinuation eisensteinJointRootHyperplane
    intertwiningSquareIntegrableExpansion truncatedWavePacketStandardization

end Langlands.Global
