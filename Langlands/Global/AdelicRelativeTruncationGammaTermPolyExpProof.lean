import Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpReduction
import Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableProof

/-! # The terms of Arthur's `Γ'` expansion paired on a Levi quotient are polynomial exponential

For standard parabolic subgroups `R ⊆ Q` and automorphic forms `φ`, `ψ` on the level of `Q`, the
Levi pairing on `M_Q(F) \ M_Q(𝔸)¹` of the `R`-term of Arthur's `Γ'` expansion of `Λ^{T₁ + X, Q} φ`
with `ψ` is integrable and a polynomial exponential function of `X`, with the exponents
`relativeGammaTermExponent`. The calculation adapts Arthur's cone transform and trace-kernel
unfolding (1981, §2, pp. 13–17) to the form pairing with polynomial weights.

* `relativeTruncationGammaTermPolyExp`: the proposition
  `RelativeTruncationGammaTermPolyExpStatement`, obtained by applying
  `relativeTruncationGammaTermPolyExp_of_integrable` to `relativeTruncationGammaTermIntegrable`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- The Levi pairing of each term of Arthur's `Γ'` expansion with an untruncated form is integrable
and polynomial exponential in the shift, with the exponents `relativeGammaTermExponent`. -/
theorem relativeTruncationGammaTermPolyExp : RelativeTruncationGammaTermPolyExpStatement :=
  relativeTruncationGammaTermPolyExp_of_integrable relativeTruncationGammaTermIntegrable

end Langlands.Global
