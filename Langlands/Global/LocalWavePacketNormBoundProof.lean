import Langlands.Global.LocalWavePacketNormBoundReduction
import Langlands.Global.AdelicLocalWavePacketProof
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicInducedInnerProductGramProof

/-! # The bound (19) of Lapid's Lemma 10 for smooth wave packets

`localWavePacketNormBound` proves `LocalWavePacketNormBoundStatement` (Lapid 2011, Lemma 10,
bound (19), p.329, for wave packets in `W_P`). It applies the reduction
`localWavePacketNormBoundReduction` to four Library theorems: Lapid's formula (4) for smooth wave
packets (`localWavePacketInnerProduct`), the finite square-integrable expansions of intertwined
vectors (`intertwiningSquareIntegrableExpansion`), the unitarity of the intertwining operators on
the imaginary axis (`intertwiningImaginaryUnitarity`) and the positivity of `(·,·)_P` in Gram form
(`inducedInnerProductGram`). -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Lapid 2011, Lemma 10, bound (19) (p.329), for wave packets in `W_P`.** For a wave packet
`Θ = ∫ ∑ j, c j x · E j (i e(x)) dx` with smooth coefficients vanishing outside a compact set `S`
on whose image the continued Eisenstein series are holomorphic, `Ω(P, P)` is finite, `Θ` is
square integrable on `G(F) \ G(𝔸)` and `∫ |Θ|² ≤ |Ω(P, P)| · ∫ Re (φ(x), φ(x))_P dx`, where
`φ(x) = ∑ j, c j x · v j`. -/
theorem localWavePacketNormBound : LocalWavePacketNormBoundStatement :=
  localWavePacketNormBoundReduction localWavePacketInnerProduct
    Langlands.Global.intertwiningSquareIntegrableExpansion
    Langlands.Global.intertwiningImaginaryUnitarity inducedInnerProductGram

end Langlands.Global
