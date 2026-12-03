import Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableReduction
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof

/-! # Integrability of the unfolded Levi integrands of the terms of Arthur's `Γ'` expansion

For standard parabolic subgroups `R ⊆ Q`, automorphic forms `φ`, `ψ` on the level of `Q`,
`g ∈ G(𝔸)`, a truncation parameter `T₁` beyond a threshold and every shift `X`, the function
`m ↦ Λ^{T₁,R} φ(ι(m) g) Γ'^Q_R(H_0(ι(m) g) − T₁, X) conj(ψ(ι(m) g))` is integrable on
`(R ∩ M_Q)(F) \ M_Q(𝔸)¹`. This estimate justifies an unfolding of the pairing that adapts the
trace-kernel substitution and Levi regrouping of Arthur 1981, §2, pp. 16–17.

* `relativeTruncationGammaTermIntegrable`: the proposition
  `RelativeTruncationGammaTermIntegrableStatement`, obtained by applying
  `ArthurTruncation.relativeTruncationGammaTermIntegrable_of_rapidDecay` to the rapid decay of
  relative truncations on Siegel sets (`relativeTruncationRapidDecay`). -/

set_option autoImplicit false

namespace Langlands.Global

/-- The unfolded Levi integrand of each term of Arthur's `Γ'` expansion of a relative truncation is
integrable on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` beyond a threshold. -/
theorem relativeTruncationGammaTermIntegrable : RelativeTruncationGammaTermIntegrableStatement :=
  ArthurTruncation.relativeTruncationGammaTermIntegrable_of_rapidDecay relativeTruncationRapidDecay

end Langlands.Global
