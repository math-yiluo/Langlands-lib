# The regularized Levi integral of square-integrable forms is their inner product

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableStatement`,
namespace `Langlands.Global`. It states one proposition,
`LeviRegularizedTruncatedInnerProductSquareIntegrableStatement`, and proves nothing. Imports:

- `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`, for the values
  `HasRegularizedLeviTruncatedInnerProduct` of the meromorphic continuation of the Levi integrals
  `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`;
- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the four
  conditions on the maximal compact subgroup and, through its imports, Lapid's space `A^2_Q`
  (`IsSquareIntegrableInducedForm`), the inner product `(·,·)_Q` (`inducedInnerProduct`), the
  twist `IsIwasawaCompact.parameterTwist` and `halfModulusParameter`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`).
  - §5.2, printed p.320: if `I(φ, ψ, T, ω)` is holomorphic near `ω = 0`, its value
    `∫^* φ ψ̄ = I(φ, ψ, T, 0)` does not depend on `T`; this is so when `φ` and `ψ` are
    square-integrable, and then `∫^* φ ψ̄ = ∫ φ ψ̄`, by the decomposition (8) and the identity
    `∫_{P \ G(𝔸)¹} Λ^{T,P}φ ψ̄ τ_P(H_P − T) = ∫_{P \ G(𝔸)¹} Λ^{T,P}φ \overline{Λ^{T,P}ψ_P}
    τ_P(H_P − T)`. Here, as throughout Lapid's paper from printed p.318 on (the convention
    fixed just before Proposition 3), `T` is sufficiently regular in the positive Weyl chamber
    of `𝔞_0^G`.
  - §5.1, printed pp.317–318: the decomposition (8)
    `φ(g) = ∑_P ∑_{γ ∈ P \ G} Λ^{T,P}φ(γ g) τ_P(H_P(γ g) − T)` (Arthur 1980, Lemma 1.5), and the
    remark that the exponents of an integrable form lie in the negative cone, so that `ω = 0`
    is in the range of convergence of the regularized integral of such a form.
  - §7, printed p.324: for `w ∈ Ω(P, Q)` and `w' ∈ Ω(P', Q)`, Lapid takes the value at `ω = 0`
    of the Levi integral `∫_K I^{M_Q}(…, T, ω) dk` of the square-integrable forms
    `M(w, λ)φ(λ)`, `M(w', λ')φ'(λ')`, twisted by `wλ` and `w'λ'`, to be their inner product
    `(M(w, λ)φ(λ), M(w', λ')φ'(λ'))_Q`; this is the case of §5.2 for `M_Q`.
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II`, Lemma 1.5, printed p.97, for the
  decomposition (8).
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid in §5.2 for the regularized inner product.

Provenance: derived. The proposition is Lapid's statement of §5.2 for the Levi component `M_Q`,
applied to twisted forms `φ_λ`, `ψ_{λ'}`, in the weighted form of `inducedInnerProduct`. Lapid's
"for `T` sufficiently regular" becomes an explicit threshold `c₀`: it depends on the fixed data
`F`, `G`, `i`, `ν`, `D`, `hρ`, `K`, `rho`, `hsmooth` and `hcalc`, and is uniform in the standard
parabolic `Q`, the measure `μ_M`, the coordinates `e`, the weight `β`, the forms `φ`, `ψ`, the
parameters `λ`, `λ'` and `T`. Lapid's independence of `T` is contained in the statement: the
value `(φ, ψ)_Q` does not depend on `T`.

*The weighted form.* As explained on the page of the definitions module, the Levi integral is
taken over `(R ∩ M_Q)(F) \ M_Q(𝔸)`, and its integrand is `β(y(m)) · F(m, k)`: a weight `β` of
the coordinates `y(m)` of `H_Q(m) ∈ 𝔞_Q`, times the product `F` of `m^{−(x + x̄')}`, the two
relative truncations, the twist `e^{ω(H_R − H_Q)}` and the cutoff `τ_R^Q`. For left
`U_Q(𝔸)`-invariant forms with `A_Q`-central exponents `x`, `x'`, the factor `F` is invariant
under the split component `A_Q`, while the weight is not. For a Haar measure `μ_M`, decomposing
`m = a m₁` with `a ∈ A_Q` and `m₁ ∈ M_Q(𝔸)¹`, the integral over `a` supplies the scalar `∫ β`,
and the rest is Lapid's integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`. The inner product `(·,·)_Q` of
`inducedInnerProduct` is written in the same weighted form, so both sides of the statement are
linear in `β` and the statement holds for every continuous compactly supported `β`, with no
normalization `∫ β = 1`.

*The twisted form.* Lapid applies §5.2 to the forms `M(w, λ)φ(λ)` of `𝒜_Q`, which are
square-integrable forms twisted by `e^{⟨wλ, H_Q⟩}`. The statement therefore concerns the twisted
forms `φ_λ = (hK S).parameterTwist φ λ`, `φ_λ(g) = φ(g) e^{⟨λ, H_Q(g)⟩}`, for arbitrary complex
`λ`, `λ'`, with the `A_Q`-central exponents `λ + ρ_Q`, `λ' + ρ_Q` as the parameters `x`, `x'` of
the weighted integral. The twists cancel in the integrand (see below), so the value does not
depend on `λ`, `λ'`.

## The statement

`LeviRegularizedTruncatedInnerProductSquareIntegrableStatement` quantifies over: `F`, `G`, `i`,
`ν`, `hG`, `hi`, a proof that `ν` is generic, `D`, `hρ`, and a subgroup `K` of `G(𝔸)` with the
four conditions of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (`hK₀`, and
`hK S` for every standard index `S`); a closed matrix embedding `rho`, a smooth structure
`hsmooth` and a commutator datum `hcalc : AdelicDifferentialCommutator F G hsmooth`. It asserts
that there is `c₀ ∈ ℝ` such that, for

- every standard index `S` (the standard parabolic `Q`, `Δ_0^Q = S.roots`), Haar measure `μ_M`
  on `M_Q(𝔸)`, `n`, linear isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ` and continuous compactly
  supported `β : ℝⁿ → ℝ`;
- all `φ, ψ ∈ A^2_Q`, i.e. `IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc`
  for `Q`, its unipotent radical and its Levi component;
- all `λ, λ' ∈ X^*(Q) ⊗ ℂ` and `T ∈ V T` with `c₀ < α(T)` for every simple relative root `α`,

`HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM T e β (λ + ρ_Q) (λ' + ρ_Q)
φ_λ ψ_{λ'} 0 ((φ, ψ)_Q)`,

where `ρ_Q = halfModulusParameter F Q`, `φ_λ = (hK S).parameterTwist φ λ`, likewise `ψ_{λ'}`, and
`(φ, ψ)_Q = inducedInnerProduct K (hK S).isCompact … μM e β φ ψ`. The weight `β` is the same on
both sides. The threshold `c₀` is chosen after the fixed data and before `S` and everything
after it.

## Why it is true

The following outline explains the statement; it is not proved here.

- *The twists cancel.* `φ ∈ A^2_Q` satisfies `φ(a g) = a^{ρ_Q} φ(g)` for `a ∈ A_Q`, so `φ_λ` has
  the `A_Q`-central exponent `λ + ρ_Q`. Since `H_Q` is left invariant under `R(F)` and the
  unipotent radicals of the `R ⊆ Q`, and `τ̂_{R'}^R` does not see the `𝔞_Q`-component of the
  height, the relative truncations commute with the twist: `Λ^{T,R}(φ_λ) = (Λ^{T,R}φ)_λ`. In the
  Levi integrand the factors `e^{⟨λ, H_Q⟩}` and `\overline{e^{⟨λ', H_Q⟩}}` cancel against
  `m^{−(λ + λ̄' + 2ρ_Q)}`, leaving `m^{−2ρ_Q} = δ_Q(m)⁻¹`; the integrand is that of `φ`, `ψ` with
  `x = x' = ρ_Q`, independent of `λ`, `λ'`.
- *Convergence near `ω = 0`.* By the square-integrability criterion, the exponents of the
  constant terms of `φ`, `ψ` along every `R ⊊ Q` lie strictly inside the negative cone of
  `(𝔞_R^Q)^*` (after the shift by `ρ_R`), so the convergence condition of §5.2 holds for `M_Q` on
  an open neighbourhood of `ω = 0`. The Levi integrals converge there, and the convergent
  integrals themselves are a continuation holomorphic at `0`; their value at `0` is the value of
  the continuation.
- *Value at `ω = 0`.* At `ω = 0` the sum over `R ⊆ Q` is, fibre by fibre in the `A_Q`-direction,
  `∫_{M_Q(F) A_Q \ M_Q(𝔸)} φ ψ̄ δ_Q⁻¹`, by Arthur's decomposition (8) for `M_Q` and the identity
  `∫ Λ^{T,R}φ ψ̄ τ_R^Q = ∫ Λ^{T,R}φ \overline{Λ^{T,R}ψ_R} τ_R^Q`. With the sign convention of
  `relativeTruncation` (Arthur's, `(−1)^{dim 𝔞_{R'}^R}` for the summand of `R' ⊆ R`), the
  decomposition (8) holds with all signs `+1`. Unfolding the sum over
  `(R ∩ M_Q)(F) \ M_Q(F)` uses that `μ_M` is a Haar measure. Integrated against `β` and over `K`
  this is `(φ, ψ)_Q`.
- *The uniform threshold.* The steps above use `T` sufficiently regular (for the absolute
  convergence of the truncated integrals and the identity above), with a threshold determined
  by `M_Q`, its minimal parabolic subgroup and `K`, not by the forms, the measure, the weight or
  the parameters. There are finitely many standard parabolic subgroups `Q`, so the maximum of
  these thresholds is a `c₀` that serves for all of them.

## Scope

The statement concerns the value at `ω = 0` only. It does not identify the continuation away
from `0`; nothing is proved here.
