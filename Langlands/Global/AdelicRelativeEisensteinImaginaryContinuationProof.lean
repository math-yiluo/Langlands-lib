import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationReduction
import Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyProof
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyProof

/-! # Imaginary-axis continuation of relative Eisenstein series

`relativeEisensteinImaginaryContinuation` proves
`RelativeEisensteinImaginaryContinuationStatement`: for nested standard parabolics
`P_L ⊆ P_J` and `ψ ∈ A^2_{P_L}`, the relative Eisenstein series
`∑_{γ ∈ P_L(F)\P_J(F)} ψ_μ(γ g)` continues meromorphically, pointwise in `g`, to a domain of
holomorphy containing the imaginary axis, whose values at imaginary parameters are automorphic
on `U_J(𝔸) M_J(F) \ G(𝔸)`. The proof applies the reduction
`relativeEisensteinImaginaryContinuationReduction` to the Library proofs of Lapid's
Proposition 6 (`eisensteinImaginaryAxisHolomorphy`) and of the automorphy of continued
relative Eisenstein series at holomorphic points (`relativeEisensteinHolomorphyAutomorphy`). -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Relative Eisenstein series on the imaginary axis** (Lapid 2011, Proposition 6, and
Bernstein–Lapid 2024, Theorem 2.3, applied to the Levi `M_J`). For `ψ ∈ A^2_{P_L}` the
relative Eisenstein series over `P_L(F)\P_J(F)` has a pointwise meromorphic continuation whose
domain of holomorphy contains `i𝔞_{P_L}^*`, which is the sum of the absolutely summable series
on a regular region, and whose values at imaginary parameters are automorphic on
`U_J(𝔸) M_J(F) \ G(𝔸)`. -/
theorem relativeEisensteinImaginaryContinuation :
    RelativeEisensteinImaginaryContinuationStatement :=
  relativeEisensteinImaginaryContinuationReduction eisensteinImaginaryAxisHolomorphy
    relativeEisensteinHolomorphyAutomorphy

end Langlands.Global
