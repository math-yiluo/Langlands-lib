# The wall relation of the inner products in Lapid's main term

Module `Langlands.Global.LocalWavePacketMainTermWallStatement` states
`Langlands.Global.WavePacketMainTermWallStatement`. The file states the proposition and does not
prove it.

## The statement

`WavePacketMainTermWallStatement` has exactly the binders and hypotheses of
`Langlands.Global.WavePacketMainTermFamilyStatement` (module
`Langlands.Global.LocalWavePacketMainTermFamilyStatement`), the same Lean `let` `innerS`, and as
its conclusion the first conjunct of the conclusion of that proposition. Its Lean text is that
of `WavePacketMainTermFamilyStatement` with the second conjunct deleted; see the Markdown page of
that module for the data.

With `innerS S t t' j j' n e β λ λ'` the inner product

`F^{e,β}_{S,t,t'}(λ, λ') = ∑_{a, a'} coeffS_{S,t,j,a}(λ) · conj(coeffS'_{S,t',j',a'}(λ')) ·
(ψS_{S,t,j,a}, ψS'_{S,t',j',a'})_S`

(`inducedInnerProduct K _ _ _ (μM S) e β`), the conclusion reads: let `(ws, cs)` be a Weyl
conjugation (`IsWeylConjugation`) from `P_S` to `P_{S₂}`, and `α ∈ Δ_0 ∖ S` a simple root such
that the real parameter map `s = realWeylParameter _ cs (π S₂)` fixes every `μ ∈ 𝔞_S^*` with
`⟨μ, α^∨⟩ = 0`, both sides read in `𝔞_0^*` through `restrictToTorus`. Let `t, t₂, t', t₂'` be
indices with

`weylParameter (cwS S₂ t₂) = weylParameter (cs) ∘ weylParameter (cwS S t)`,
`weylParameter (cwS' S₂ t₂') = weylParameter (cs) ∘ weylParameter (cwS' S t')`.

If `λ = i x ∈ DMS` and `λ' = i x' ∈ DMS'` (`imaginaryParameter`) satisfy
`⟨tλ + t' conj(λ'), α^∨⟩ = 0`, then for all `j`, `j'`, all linear coordinates
`e : ℝⁿ ≃ 𝔞_S^*`, the transported coordinates `e₂ = s ∘ e : ℝⁿ ≃ 𝔞_{S₂}^*`, and every
continuous compactly supported weight `β` with `∫ β = 1`,

`F^{e,β}_{S,t,t'}(λ, λ') = F^{e₂,β}_{S₂,t₂,t₂'}(λ, λ')`.

So `WavePacketMainTermFamilyStatement` is the conjunction of this proposition and of the
statement of its second clause, the value at the origin.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), §8, p.328 (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`),
where Lapid groups the main terms into `(G, M)`-families following J. Arthur, *On a family of
distributions obtained from Eisenstein series II: Explicit formulas*, Amer. J. Math. 104 (1982),
§§1–2 (`arthur-1982-eisenstein-distributions-II`). The relation above is the compatibility of
`d_Q` and `d_{Q'}` on the common wall of adjacent chambers, Arthur 1982, pp.1298–1299: with
`ν = tλ`, `ν' = t'λ'`, the functional equation gives `M(t₂, λ) = M(s, ν) M(t, λ)` and
`M(t₂', λ') = M(s, ν') M(t', λ')`, the operator `M(s, ·)` depends only on the projection to
`(𝔞_S^L)^*` with `Δ_0^L = S ∪ {α}` (Arthur's (1.3)), the wall condition says that `ν` and `ν'`
have the same such projection, and `M(s, ν)` is unitary on the imaginary axis for the measures
that correspond under `s`.
