# Exponents and measures of the `Q`-term of Lapid's twisted integral

Module `Langlands.Global.AdelicTwistedPairingExponentIdentity`, namespace
`Langlands.Global.ArthurTruncation`.

Two auxiliary facts for the proof that Lapid's regularized integrals `I_P(φ, ψ, τ̂_P, T, ω)` are
polynomial exponential in `T` (Lapid 2011, Lemma 5 (2), p.321). Lapid states the set of exponents
`⋃_{R ⊆ Q ⊆ P} (ω_Q + E_R(φ) + conj E_R(ψ))` without proof; the identity below is the computation
that produces it from the exponents of formula (11) for the Levi subgroup `M_Q` and the exponent
of the integral over the split component.

Throughout, `𝓕` is the canonical standard parabolic family and `Q` the standard parabolic subgroup
with `Δ_0^Q = SQ ⊆ Δ_0`.

## The exponent identity

`twistedPairingConeExponent_comp_weightCoordinates_add`. Let `S ⊆ Q` be standard parabolic subgroups, `λ`, `λ'`
complex parameters of `S`, and `κ = λ|_{𝔞_Q}`, `κ' = λ'|_{𝔞_Q}` their restrictions
(`nestedExponentRestrict`). For `ω ∈ 𝔞_{0,ℂ}^*`, as real-linear forms of `T ∈ 𝔞_0`:

`twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q)(t(T)) + ⟨λ + conj λ' − 2ρ_S, (T − T_Q)_S⟩
  = ω(T_Q − T_G) + ⟨λ + conj λ' − 2ρ_S, (T − T_G)_S⟩`.

Here `t(T) = (ϖ_α(T))_{α ∈ Δ_0 ∖ SQ}` (`weightCoordinates`), the second summand on the left is
`relativeTruncatedInnerProductExponent` (the exponents of Lapid's formula (11) for `M_Q`), and the
second summand on the right is `truncatedInnerProductExponent`, so that the right side is an
element of the exponent set of `RegularizedTruncatedInnerProductPolyExpStatement`.

Proof. Put `Y = T_Q − T_G`. The vector with coordinates `t(T)` is `Y`
(`splitCoordinateVector_weightCoordinates`), so
`twistedPairingConeExponent ω Λ (t(T)) = ω(Y) + ⟨Λ, Y_Q⟩` (`relativeSplitVector_coneIndex`). Since
`T − T_G = (T − T_Q) + Y`, it remains to see that
`⟨λ + conj λ' − 2ρ_S, Y_S⟩ = ⟨κ + conj κ' − 2ρ_Q, Y_Q⟩`. The vector `Y` lies in `𝔞_Q`, so it is
its own projection to `𝔞_Q`, and the Library theorem `nestedExponentPairing` gives
`⟨z, Y_S⟩ = ⟨z|_{𝔞_Q}, Y_Q⟩` for every parameter `z` of `S`. Restriction is linear, commutes with
conjugation (second part of `nestedExponentPairing`) and maps `ρ_S` to `ρ_Q`
(`nestedExponentRestrict_halfModulusParameter`).

## The two quotient measures

* `parabolicNormOneQuotientMeasure_eq_smul`: for a Haar measure `μ₁` of `G(𝔸)¹`, the quotient
  measure `parabolicNormOneQuotientMeasure i ν J μ₁` on `P(F) \ G(𝔸)¹` is
  `haarScalarFactor μ₁ haar` times the quotient of the canonical Haar measure, because
  `μ₁ = haarScalarFactor μ₁ haar • haar`.
* `integral_parabolicNormOneQuotientMeasure_eq`: for `S ⊆ Δ_0` and a function `g` on `G(𝔸)¹`,
  with `Γ` the group of rational points of the parabolic `P_S` of the canonical family in `G(𝔸)¹`
  (`parabolicRationalNormOneSubgroup`): integrability of `q ↦ g(q.out)` for the Haar quotient by
  `Γ` implies integrability for `parabolicNormOneQuotientMeasure i ν S μ₁`; integrability for
  `parabolicNormOneQuotientMeasure i ν S haar` implies integrability for the Haar quotient by `Γ`;
  and the integral for `parabolicNormOneQuotientMeasure i ν S μ₁` is `haarScalarFactor μ₁ haar`
  times the integral for the Haar quotient by `Γ`. The two subgroups of `G(𝔸)¹` are equal
  (`parabolicNormOneSubgroup_eq_familyParabolic`).
