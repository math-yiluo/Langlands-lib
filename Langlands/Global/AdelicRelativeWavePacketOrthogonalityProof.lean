import Langlands.Global.AdelicRelativeWavePacketOrthogonalityReduction
import Langlands.Global.AdelicEisensteinRegularParameterProof
import Langlands.Global.LeftCosetProductMeasureProof
import Langlands.Global.AdelicRelativeWavePacketDescentProof
import Langlands.Global.AdelicLocalWavePacketStatement
import Langlands.Global.AdelicLocalWavePacketProof

/-! # Orthogonality of non-associate relative wave packets on `[G]`

`relativeWavePacketOrthogonality` proves `RelativeWavePacketOrthogonalityStatement` (Lapid 2011,
Proposition 2, with `Ω(P, P') = ∅`, in the form on `[G] = A_G G(F) \ G(𝔸)` used by Getz–Hahn
§10.5). It applies the transfer `relativeWavePacketOrthogonality_of_innerProduct` to Lapid's
Proposition 2 (`wavePacketInnerProduct_of_local localWavePacketInnerProduct`), the nonemptiness of
regular parameter regions (`eisensteinRegularParameter`), the factorization of discrete quotient
measures (`LeftCosetSpace.productQuotientMeasure`) and the descent of relative wave packets to
`[G]` (`relativeWavePacketDescent`). -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Lapid 2011, Proposition 2, with `Ω(P, P') = ∅`, on `[G]`.** For presented standard
parabolics `P = MU` and `P' = M'U'` such that no rational point `w` and no `c : M' → M` satisfy
`IsWeylConjugation p l p' l' w c`, wave packets of `P` and `P'` over `i(𝔞_M^G)^*` and
`i(𝔞_{M'}^G)^*` that are square integrable on `[G]` are orthogonal there. -/
theorem relativeWavePacketOrthogonality : RelativeWavePacketOrthogonalityStatement :=
  relativeWavePacketOrthogonality_of_innerProduct
    (wavePacketInnerProduct_of_local localWavePacketInnerProduct)
    eisensteinRegularParameter LeftCosetSpace.productQuotientMeasure relativeWavePacketDescent

end Langlands.Global
