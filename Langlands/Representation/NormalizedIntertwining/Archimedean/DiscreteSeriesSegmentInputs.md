# Inputs of the archimedean diagram of normalized operators on discrete series segments

This module states four inputs of Mœglin–Waldspurger's Lemma I.8 (ii) for discrete series
blocks over `GL_N(ℝ)` and `GL_N(ℂ)`: Proposition I.10 for discrete series blocks, and the
realization, factorization and regularity inputs of the diagram. Apart from the holomorphy
statement, it uses the notation of `DiscreteSeriesSegmentDiagramFor` in
`Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs`.

- `π_i` (`i < m`) are irreducible admissible discrete series blocks of `GL_{n_i+1}(F)`
  (`IsDiscreteSeriesBlock`, MW §I.3), `x_i ∈ ℝ` and `b_i = k_i / 2`.
- `J_i` realizes MW's `J(π_i, x_i, x_i + k_i)` (`IsSegmentQuotient`, MW §I.5): it is
  irreducible and admissible and is a quotient of `π_i[x_i + k_i] × ⋯ × π_i[x_i]`.
  `I(J, t)` is the induction of `J_1[t_1] ⊗ ⋯ ⊗ J_m[t_m]` from the shape
  `segmentBlockShape n k`.
- `μ(t)_i = t_i + x_i + b_i`, and `λ(t)` (`segmentParameter k (μ t)`) is the affine
  parameter map whose entries at the positions of segment `i` are
  `μ(t)_i + b_i, …, μ(t)_i − b_i` in `segmentShape n k`. So `λ(0)` lists the exponents
  `x_i + k_i, …, x_i` of `J_i`. In MW's centred notation `J_i` is
  `J(π_i, −b_i, b_i)[x_i + b_i]` and MW's parameter is `μ(t)`.
- `w` (`segmentReversal k`) reverses every segment.
- For `w' ∈ S_r`, `π' = w'⁻¹π` and `λ'(t) = w'⁻¹λ(t)`. The families in
  `t ∈ ℂ^m` are restrictions along `λ'`, `w'λ'` or `ww'λ'` (`IsRestrictedPresentation`)
  of the normalized operators for `ψ_c`. The presentation predicates `H₂`,
  `H₃`, `H₄` and `H₆` describe `A₂ = N(w, w'π', w'λ'(t))`,
  `A₃ = N(ww', π', λ'(t))`, `A₄ = N(σw, w'π', w'λ'(t))` and
  `N(σ, ww'π', ww'λ'(t))`, respectively.

All four statements are conjunctions of the `ℝ` and `ℂ` versions with
`realParameterSystem` and `complexParameterSystem`.

## Holomorphy for discrete series

`DiscreteSeriesHolomorphyFor F S` concerns any shape `B` and blocks `δ_j` that are
irreducible admissible discrete series. For every `σ` and every `s` with
`Re(s_i − s_j) > −1` for all `i < j`, the normalized operator `N(σ, δ, ·)` for `ψ_a` is
holomorphic at `s` (`IsNormalizedHolomorphicAt`) and every value there is nonzero.

This is MW Proposition I.10, printed p. 639, for discrete series blocks. A discrete series
`δ` is the product of the single segment `J(δ, 0, 0) = δ` with exponent `v = 0`, so MW's
number `e(δ) = 2 (1/2 − |v|)` is `1`, and the hypothesis `Re(s_i − s_j) > −min_h e(δ_h)` of
the Proposition is `Re(s_i − s_j) > −1`. MW prove the Proposition by Lemma I.8 (ii); for
discrete series blocks every segment there has length one, so `w = 1`, and the proof of the
Lemma rests on the statements of §I.5–§I.7 for pairs and on §I.1. In the reduction
`DiscreteSeriesSegmentDiagramReductionStatement`, this statement, applied to the discrete
series blocks `π'` at `λ'(s)`, gives the holomorphy at `s` of the arrows starting at
`I(π', λ'(s))` and the nonvanishing of their values; in the proof of Lemma I.8 (ii), printed
p. 634, MW obtain these from the condition (*) and §I.1 (2).

## Realization

`DiscreteSeriesSegmentRealizationFor F S` assumes the block data above. For every
`w' ∈ S_r` it gives the following.

1. The family `A₂` is holomorphic at every `t ∈ ℂ^m`.
2. There are maps of `(𝔤, K)`-modules `E(t) : I(J, t) → I(ww'π', ww'λ'(t))`
   that are given by a single linear map `e` on the compact charts
   (`compactRestriction (E t f) = e (compactRestriction f)` for all `t`, `f`),
   are injective for every `t`, and whose range equals the range of every value of
   `A₂` at `t`.

This is MW §I.8, printed p. 633: the operator `N(w, δ, λ(s))` is well defined, it does not
depend on `s` when the induced representations are realized in spaces independent of `s`,
and its image is the submodule `I(J, s)`. The identity `w'λ'(t) = λ(t)` restores the original
grouping of the segments. Within a segment the entries of `λ(t)` decrease by `1`, and
discrete series are tempered, so the operator is holomorphic at every `t` by §I.1 (2),
printed p. 607. On segment `i`, varying `t_i` applies a common twist by `|det|^{t_i}`, which
leaves the normalized operator unchanged in the compact picture (invariance under the
diagonal translations, §I.1, printed p. 607). At `t = 0` the reversal operator of segment `i`
maps the standard module `π_i[x_i + k_i] × ⋯ × π_i[x_i]` onto its Langlands quotient. That
quotient is the unique irreducible quotient of the standard module, so it is isomorphic to
`J_i`.

## Factorization

`DiscreteSeriesSegmentQuotientFactorizationFor F S` takes the same block data and
any `σ, w' ∈ S_r`. Fix a family `E` with the three properties of item 2 above.
A presentation `Q` presents `N_σ` if there is a restricted presentation `P₆` of
`N(σ, ww'π', ww'λ'(t))` such that

```
P₆.den t • Q.num t f = Q.den t • P₆.num t (E t f)
```

for every `t` and `f`. At every `t` at which `A₂`, `A₄` and `N_σ` are
holomorphic, all choices of their values satisfy `N_σ(t) h = A₄(t) f` whenever
`E(t) h = A₂(t) f`, as functions on `GL_N(F)`.

This is the commutativity of the square through `I(J, s)` in MW Lemma I.8 (i), printed
p. 634, where `N_σ(s)` is defined as the restriction of `N(σ, wπ, wλ(s))` to `I(J, s)`;
the commutativity comes from §I.1 (1).

## Image and holomorphy at `s`

`DiscreteSeriesSegmentDiagramAtPointFor F S` has the hypotheses of
`DiscreteSeriesSegmentDiagramFor`:

* the block data above, `σ, w' ∈ S_r` and `s ∈ ℂ^m`;
* the conditions (a) `Re(λ'(s)_i − λ'(s)_j) > −1` for `i < j`, (b) `σ` increasing on
  each segment, and (c) `Re(μ(s)_i − μ(s)_j) > −1` for `i < j`.

It concludes:

1. every value of `A₂` at `s` and every value of `A₃` at `s` have the same image,
   as sets of functions on `GL_N(F)`;
2. `A₄` is holomorphic at `s`;
3. for every family `E` with the three properties of the realization, `N_σ` is
   holomorphic at `s`.

This is MW Lemma I.8 (ii), printed pp. 634–638: under condition (P), the operator
`N(ww', π', λ'(0))` has image all of `I(J, 0)`, and `N_σ` is holomorphic at `0`. MW state
the Lemma at `s = 0` with `λ'(0)` ordered by (*); the statement here is at an arbitrary `s`,
with (*) replaced by (a). Condition (P) is obtained from (a) and (c) as in the proof of
Proposition I.10, printed pp. 639–640. MW
derive the holomorphy of `N_σ` from the surjectivity of `A₃`: it gives a right inverse of
`A₃` onto `I(J, s)` that is holomorphic at `s` as a linear map, and `N_σ` is `A₅` composed
with that right inverse.

The four statements are the inputs, besides the restricted cocycle relation
`RestrictedCocycleStatement`, of the implication
`DiscreteSeriesSegmentDiagramReductionStatement`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. See §I.1, printed p. 607, for common
twists, the cocycle (1) and the holomorphy (2), §I.3 for discrete series, §I.5, printed
p. 612, for `J(δ, a, b)`, §I.8, printed pp. 633–638, for the realization, the Lemma and its
proof, and §I.10, printed pp. 639–640, for Proposition I.10 and the bound.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The retained source is `moeglin-waldspurger-1989-residual-spectrum` with
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
