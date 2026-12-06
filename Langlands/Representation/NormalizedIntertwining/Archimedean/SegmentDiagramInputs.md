# Inputs of the archimedean diagram of normalized operators on segments

This module states the realization, factorization and regularity inputs of
Mœglin–Waldspurger's Proposition I.11 for `GL_N(ℝ)` and `GL_N(ℂ)`. It uses the notation of
`SegmentDiagramFor` in
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram`.

- `π_i` (`i < m`) are blocks of `GL_{n_i+1}(F)` and `b_i = k_i / 2`.
- `J_i` is isomorphic (`IsIsomorphicToRange`) to the image `J(π_i, -b_i, b_i)` of
  a value of `N(w_i, π_i[b_i] ⊗ ⋯ ⊗ π_i[-b_i], 0)`, and `I(J, t)` is the induction
  of `J_1[t_1] ⊗ ⋯ ⊗ J_m[t_m]` from the shape `segmentBlockShape n k`.
- `λ(t)` (`segmentParameter k t`) is the affine parameter map whose entries at the
  positions of segment `i` are `t_i + b_i, …, t_i − b_i` in `segmentShape n k`.
- `w` (`segmentReversal k`) reverses every segment.
- For `w' ∈ S_r`, `π' = w'⁻¹π` and `λ'(t) = w'⁻¹λ(t)`. The families in
  `t ∈ ℂ^m` are restrictions along `λ'`, `w'λ'` or `ww'λ'` (`IsRestrictedPresentation`)
  of the normalized operators for `ψ_c`. The presentation predicates `H₂`,
  `H₃`, `H₄` and `H₆` describe `A₂ = N(w, w'π', w'λ'(t))`,
  `A₃ = N(ww', π', λ'(t))`, `A₄ = N(σw, w'π', w'λ'(t))` and
  `N(σ, ww'π', ww'λ'(t))`, respectively.

All three statements are conjunctions of the `ℝ` and `ℂ` versions with
`realParameterSystem` and `complexParameterSystem`.

## Realization

`SegmentRealizationFor F S` assumes irreducible admissible `π_i` and blocks
`J_i` with the image witnesses above. `SegmentRealizationStatement` gives the
following for every `w' ∈ S_r` in both fields.

1. The family `A₂` is holomorphic at every `t ∈ ℂ^m`.
2. There are maps of `(𝔤, K)`-modules `E(t) : I(J, t) → I(ww'π', ww'λ'(t))`
   that are given by a single linear map `e` on the compact charts
   (`compactRestriction (E t f) = e (compactRestriction f)` for all `t`, `f`),
   are injective for every `t`, and whose range equals the range of every value of
   `A₂` at `t`.

MW identifies `A₂` with the induction of the individual reversal operators in
§I.8, printed p. 633. The identity `w'λ'(t) = λ(t)` restores the original
grouping of the segments. On segment `i`, varying `t_i` applies a common twist
by `|det|^{t_i}`. The normalized operator is unchanged in the compact picture
under a common twist by §I.1, printed p. 607. Thus the supplied regular
segment values give regularity of `A₂` throughout `ℂ^m`. Induction in stages
and exactness of induction identify its image with the induction of the
images of those operators, namely the `J_i[t_i]`. On compact charts, the
common twists cancel in the ratio of inducing characters for the embedding,
so one linear map `e` serves for all `t`.

The regular values and the identifications of their images with `J_i` are
hypotheses for this argument. MW uses discrete series in §I.8 and establishes
the image construction for generic unitary blocks in §I.11, printed p. 640.

## Factorization

`SegmentQuotientFactorizationFor F S` takes the same block data and
any `σ, w' ∈ S_r`. Fix a family `E` with the three properties of item 2 above.
In `SegmentQuotientFactorizationStatement`, a presentation `Q` presents `N_σ`
if there is a restricted presentation `P₆` of `N(σ, ww'π', ww'λ'(t))` such that

```
P₆.den t • Q.num t f = Q.den t • P₆.num t (E t f)
```

for every `t` and `f`. At every `t` at which `A₂`, `A₄` and `N_σ` are
holomorphic, all choices of their values satisfy `N_σ(t) h = A₄(t) f` whenever
`E(t) h = A₂(t) f`, as functions on `GL_N(F)`.

This is the commutativity through `I(J, t)` in MW §I.11 (i), with the
definition of `N_σ` from §I.8, printed p. 634. The factorization is conditional
on the regular presentations of the three families at the parameter in
question. Where the witness `P₆` is also regular, one can use its value and
§I.1 (1) to obtain the identity
`N_σ(t) h = N(σ, …)(E(t) h) = N(σ, …)(A₂(t) f) = A₄(t) f`.
This applies on the dense open set where the chosen denominators are nonzero.
Near a point where `A₂`, `A₄` and `N_σ` are holomorphic, fix the compact image
of `f`. On each finite-dimensional `K`-isotypic subspace, the chart of
`A₂(t) f` varies holomorphically in the range of `e`. The linear inverse
of `e` on that range gives the holomorphic chart of `h`. Continuity then gives
the identity at the point, even when the denominator of `P₆` vanishes there.

## Image and holomorphy at `s`

`SegmentDiagramAtPointFor F S` has the hypotheses of `SegmentDiagramFor`:

* the `π_i` are irreducible, admissible, unitarizable and generic;
* `ε ≤ 1`, and each `π_i` has a presentation `δ_1[v_1] × ⋯ × δ_q[v_q]`
  (`IsProductPresentation`) by irreducible admissible discrete series with
  `|v_l| < 1/2` and `ε ≤ 1 − 2|v_l|`;
* the `J_i` are as above, and `σ, w' ∈ S_r`, `s ∈ ℂ^m`;
* MW's conditions (a) `Re(λ'(s)_i − λ'(s)_j) > −ε` for `i < j`, (b) `σ` increasing on
  each segment, and (c) `Re(s_i − s_j) > −ε` for `i < j`.

It concludes:

1. every value of `A₂` at `s` and every value of `A₃` at `s` have the same image,
   as sets of functions on `GL_N(F)`;
2. `A₄` is holomorphic at `s`;
3. for every family `E` with the three properties of the realization, `N_σ` is
   holomorphic at `s`.

The image assertion is the surjectivity of `A₃` onto the realized copy of
`I(J, s)` in MW §I.11 (ii), using the image of `A₂` supplied by §I.8.
The holomorphy assertions concern the two arrows ending at
`I(σww'π', σww'λ'(s))` that start at `I(w'π', w'λ'(s))` and `I(J, s)`.
The common bound `ε` is at most MW's `e(J)`, so the strict inequalities with
`−ε` imply those with `−e(J)`. At each parameter the image of a realization
equals the image of the regular value of `A₂`. Two realizations therefore
differ by an automorphism of `I(J, t)` constant in the compact picture.
Precomposing with that automorphism preserves holomorphy of `N_σ`.

The three statements are the inputs, besides Proposition I.10 and the restricted
cocycle relation `RestrictedCocycleStatement`, of the implication
`SegmentDiagramReductionStatement`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. See §I.1, printed p. 607, for common
twists and the cocycle (1), §I.8, printed pp. 633–634, for the realization and
restriction to the image, §I.10, printed p. 639, for the bound, and §I.11,
Proposition and proof, printed pp. 640–643.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The retained source is `moeglin-waldspurger-1989-residual-spectrum` with
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
