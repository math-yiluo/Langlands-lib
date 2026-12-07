import Langlands.Global.AdelicLocalWavePacketStatement
import Langlands.Global.AdelicLocalWavePacketProof

/-! # Lapid's Proposition 2: square integrability and inner products of wave packets

`wavePacketInnerProduct` proves `WavePacketInnerProductStatement` (Lapid 2011, Proposition 2,
p.314; proof in §8, p.328). It applies the reduction `wavePacketInnerProduct_of_local` to
`localWavePacketInnerProduct`, the form of Proposition 2 for wave packets whose coefficients
vanish outside a compact set on which the continued Eisenstein series and the expansion
coefficients of the intertwined vectors are holomorphic. In `WavePacketInnerProductStatement`
these functions are holomorphic on all of `i𝔞_P^*`, so the compact set can be taken to be the
union of the supports of the coefficients. -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Lapid 2011, Proposition 2 (p.314).** For wave packets `Θ` and `Θ'` built from the
continued Eisenstein series of finite families in `A^2_P` and `A^2_{P'}`, with smooth compactly
supported coefficients, `Θ` and `Θ'` are square integrable on `G(F) \ G(𝔸)` and
`(Θ, Θ') = ∫ ∑ t, (M(w t, λ)φ(λ), φ'(w_t λ))_{P'} dλ`. -/
theorem wavePacketInnerProduct : WavePacketInnerProductStatement :=
  wavePacketInnerProduct_of_local localWavePacketInnerProduct

end Langlands.Global
