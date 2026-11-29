# The value at the origin of the `(G, M)`-family of Lapid's main terms

Module `Langlands.Global.LocalWavePacketMainTermOriginStatement` states
`Langlands.Global.WavePacketMainTermOriginStatement`. The file states the proposition and does
not prove it.

The proposition is the second clause of `Langlands.Global.WavePacketMainTermFamilyStatement`
(module `Langlands.Global.LocalWavePacketMainTermFamilyStatement`), stated separately with
exactly the same binders and hypotheses. Its conclusion is word for word the second conjunct of
that statement, so `WavePacketMainTermFamilyStatement` is the conjunction of its first clause
and this proposition.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9), §8,
  p.328 (PDF page 337). For associate `P`, `P'` Lapid first reduces to `P' = P` by choosing
  `w ∈ Ω(P, P')` and changing the family `φ'` on `P'` into a family on `P`. He prints the new
  family as `M(w, λ)φ'(wλ)`, which does not type-check: by his definition on pp.311–312 (PDF
  pages 320–321), `M(w, λ)` maps `A_P` to `A_{P'}`, while `φ'(wλ)` already lies in
  `A^2_{P'}`. The correctly typed pullback is `λ ↦ M(w⁻¹, wλ)φ'(wλ)` in `A^2_P`, with
  `M(w⁻¹, wλ)` from `A^2_{P'}` to `A^2_P`. He then regroups (18) as a sum over
  `s ∈ Ω(P, P)` of `(G, M)`-families. With the printed variable `Λ = sλ' − λ` the coefficient
  is `d_Q(λ; Λ) = (φ(λ + μ), M_{Q|P}(λ)⁻¹ M_{Q|P}(s, s⁻¹(λ + Λ)) φ'(s⁻¹(λ + Λ) + μ))_P`.
  (The page of `WavePacketMainTermFamilyStatement` uses the reflected variable `Λ = λ − sλ'`,
  so it writes `s⁻¹(λ − Λ)` in both places. Both conventions give the same value at `Λ = 0`.)
  That value is `(φ(λ + μ), M(s, s⁻¹λ) φ'(s⁻¹λ + μ))_P`. Lapid identifies the integral of the
  sum over `s` of these values with the right side of (4), p.314 (PDF page 323), "by adjointness
  and change of variable". This
  proposition is the adjointness step, for the finite expansions of the vectors involved and for
  associate `P`, `P'` without reducing to `P' = P` first.
- J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit
  formulas*, Amer. J. Math. 104 (1982), registered as `arthur-1982-eisenstein-distributions-II`
  (PDF page = printed page − 1288): §1, pp.1292–1293, the operators `M_{P₁|P}(s, λ)` from
  `A^2(P)` to `A^2(P₁)` for `s ∈ W(𝔞_M, 𝔞_{M₁})` and their functional equation (1.2); §2,
  pp.1296–1299, the functions `d_Q` and their `(G, M)`-family property, which Lapid follows.

## The data

The data and hypotheses are those of `WavePacketMainTermFamilyStatement`; see its Markdown page
`Langlands/Global/LocalWavePacketMainTermFamilyStatement.md`. For standard parabolic subgroups
`P = P_J`, `P' = P_{J'}`:

- `φ_j(λ) = ∑_l b_{j,l}(λ) v_{j,l}` and `φ'_{j'}(λ') = ∑_{l'} b'_{j',l'}(λ') v'_{j',l'}`, with
  `v_{j,l} ∈ A^2_P`, `v'_{j',l'} ∈ A^2_{P'}` and entire coefficients;
- representatives `(w t, cw t)` of elements of `Ω(P, P')` and expansions
  `M(w t, λ) φ_j(λ) = ∑_a coeff_{t,j,a}(λ) ψ_{t,j,a}` in `A^2_{P'}`;
- for every standard `S`, representatives `(wS S t, cwS S t)` of elements of `Ω(P, S)` and
  `(wS' S t', cwS' S t')` of elements of `Ω(P', S)`, and expansions
  `M(t, λ)φ_j(λ) = ∑_a coeffS_{S,t,j,a}(λ) ψS_{S,t,j,a}` and
  `M(t', λ')φ'_{j'}(λ') = ∑_{a'} coeffS'_{S,t',j',a'}(λ') ψS'_{S,t',j',a'}` in `A^2_S`.

All expansions hold for `Re λ` sufficiently regular (`IsStandardRegularParameter`), and the
coefficients are meromorphic in linear coordinates with domains of holomorphy `DM`, `DMS`,
`DMS'`. The Lean `let` `innerS S t t' j j' n e β λ λ'` is

`F^{e,β}_{S,t,t'}(λ, λ') = ∑_{a, a'} coeffS_{S,t,j,a}(λ) · conj(coeffS'_{S,t',j',a'}(λ')) ·
(ψS_{S,t,j,a}, ψS'_{S,t',j',a'})_S`,

the inner product being `inducedInnerProduct K _ _ _ (μM S) e β`.

## The statement

Let `t₀ ∈ ΩS J` represent the identity of `Ω(P, P)` (the map
`weylParameter (Standard.leviToParabolic i ν J.roots) (cwS J t₀) (π J)` is the identity), let
`w = w tw` represent an element of `Ω(P, P')`, and let `t' ∈ ΩS' J` represent its inverse on
parameters (`weylParameter (cwS' J t') (π J) ∘ weylParameter (cw tw) π' = id`). Let `x` be a real
parameter of `P` and `λ = imaginaryParameter F _ x = i x`, with `λ ∈ DM`, `λ ∈ DMS` and
`wλ = weylParameter _ (cw tw) π' λ ∈ DMS'`. Then for all `j`, `j'`, coordinates
`e : ℝⁿ ≃ 𝔞_P^*`, the transported coordinates `e₂` of `𝔞_{P'}^*` (`e₂ y = w(e y)`, with
`realWeylParameter`) and every continuous compactly supported `β` with `∫ β = 1`,

`F^{e,β}_{P,t₀,t'}(λ, wλ) = ∑_a ∑_{l'} coeff_{tw,j,a}(λ) · conj(b'_{j',l'}(wλ)) ·
(ψ_{tw,j,a}, v'_{j',l'})_{P'}`,

the inner product on the right being `inducedInnerProduct` for `μM'`, `e₂` and `β`.

On the left, `∑_a coeffS_{J,t₀,j,a}(λ) ψS_{J,t₀,j,a}` is `M(t₀, λ)φ_j(λ) = φ_j(λ)` and
`∑_{a'} coeffS'_{J,t',j',a'}(wλ) ψS'_{J,t',j',a'}` is `M(t', wλ)φ'_{j'}(wλ)`; on the right,
`∑_a coeff_{tw,j,a}(λ) ψ_{tw,j,a}` is `M(w, λ)φ_j(λ)`. So the identity reads

`(φ_j(λ), M(t', wλ) φ'_{j'}(wλ))_P = (M(w, λ) φ_j(λ), φ'_{j'}(wλ))_{P'}`,

the adjointness `M(w⁻¹, wλ)^* = M(w, λ)` on the imaginary axis, for associate parabolics
`P`, `P'`.

When `P' = P`, as in Lapid after his reduction, `w` is an element of `Ω(P, P)` and `t'`
represents the self-Weyl element `s = w⁻¹ ∈ Ω(P, P)`, with `s⁻¹λ = wλ`. Then the left side is
`(φ_j(λ), M(s, s⁻¹λ) φ'_{j'}(s⁻¹λ))_P`. This has the form of Lapid's value
`(φ(λ + μ), M(s, s⁻¹λ) φ'(s⁻¹λ + μ))_P` of `d_Q(λ; Λ)` at `Λ = 0`, with the families evaluated
at the single parameter `λ`. The right side `(M(w, λ)φ_j(λ), φ'_{j'}(wλ))_P` is the summand at
`w` of the integrand on the right side of (4).

## Use

`Langlands.Global.WavePacketMainTermOriginReductionStatement` (module
`Langlands.Global.LocalWavePacketMainTermOriginReduction`) derives this proposition from
`IntertwiningSquareIntegrableExpansionStatement`; the theorem
`Langlands.Global.wavePacketMainTermOriginReduction` there proves that implication.
