import Langlands.Global.ArthurNormOneFamilyEstimateProof

/-! # Arthur's norm-one family estimate on sets of truncation parameters: proof

`normOneFamilyEstimateOn` proves `NormOneFamilyEstimateOnStatement`: for every compact subgroup
`K` with `P₀(𝔸) K = G(𝔸)` there is a threshold, chosen before the set `U` of truncation
parameters, beyond which the family estimate of Arthur 2005, Proposition 13.2(b) and
(13.5)–(13.6) (Arthur 1980, Lemma 1.4) holds with one differentiability order, one finite set of
differential operators and one constant for all parameters of `U`, whenever every simple root has
bounded absolute value on `U`. The proof is `exists_isNormOneFamilyEstimate_on` of
`Langlands.Global.ArthurNormOneFamilyEstimateProof`. -/

noncomputable section
set_option autoImplicit false

universe u w

namespace Langlands.Global.ArthurTruncation

/-- Arthur's norm-one family estimate with common constants on every set of truncation
parameters on which the simple roots have bounded absolute values. -/
theorem normOneFamilyEstimateOn : NormOneFamilyEstimateOnStatement.{u, w} := by
  intro F _ _ G _ _ _ T i _ ν K hG hi hν D hK hρ d e N hsmooth At ρ hN hClosed
  exact exists_isNormOneFamilyEstimate_on.{u, w} hG hi hν D hK hρ At ρ hN hClosed

end Langlands.Global.ArthurTruncation
