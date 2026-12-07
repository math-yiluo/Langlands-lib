# Reduction of the archimedean segment diagram for discrete series to its inputs

## Statement

`DiscreteSeriesSegmentDiagramReductionStatement` is the implication

```lean
DiscreteSeriesHolomorphyStatement →
  RestrictedCocycleStatement →
  DiscreteSeriesSegmentRealizationStatement →
  DiscreteSeriesSegmentQuotientFactorizationStatement →
  DiscreteSeriesSegmentDiagramAtPointStatement →
  DiscreteSeriesSegmentDiagramStatement
```

Its conclusion is Mœglin–Waldspurger's Lemma I.8 (ii), for discrete series blocks, for
`GL_N(ℝ)` and `GL_N(ℂ)`, in the form used in §I.10 and §I.11
(`DiscreteSeriesSegmentDiagramStatement`, in
`Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs`). It has
five hypotheses.

- `DiscreteSeriesHolomorphyStatement` gives the holomorphy and nonvanishing of
  normalized operators on discrete series blocks for `Re(s_i − s_j) > −1`, `i < j`:
  Proposition I.10 for discrete series.
- `RestrictedCocycleStatement` gives the cocycle relation of §I.1 (1) for
  families restricted along a parameter map, with denominators cleared at
  every point.
- `DiscreteSeriesSegmentRealizationStatement` gives the realization `E(t)` of `I(J, t)` as
  the image of `N(w, w'π', w'λ'(t))`.
- `DiscreteSeriesSegmentQuotientFactorizationStatement` gives the commutativity through
  `N_σ`.
- `DiscreteSeriesSegmentDiagramAtPointStatement` supplies the image equality and the
  holomorphy of `A₄` and `N_σ` at `s` from Lemma I.8 (ii).

The four statements other than the cocycle relation are in
`Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs`.

## Origin of the implication

This follows MW's proof of Lemma I.8, printed pp. 634–638. The realization supplies `E`
with the properties required by `DiscreteSeriesSegmentDiagramFor`.

(i) Commutativity. Where the six families are holomorphic, the two triangles
`A₃ = A₂ ∘ A₁` and `A₅ = A₄ ∘ A₁` follow from the restricted cocycle relation
along `λ'`. Dividing by the nonzero denominators gives the relation between
the values. The square `N_σ(t) h = A₄(t) f` for `E(t) h = A₂(t) f` is the
factorization input.

(ii) Holomorphy at `s`. Condition (a) is the hypothesis of Proposition I.10 for the discrete
series blocks `π'` at `λ'(s)`; this replaces MW's use of the condition (*) and §I.1 (2),
printed p. 634. It makes `N(w', π', ·)`, `N(ww', π', ·)` and `N(σww', π', ·)` holomorphic
at `λ'(s)` with nonzero values. The map `λ'` is complex affine, so the restricted families
are holomorphic at `s` with the same values. This gives holomorphy at `s` of `A₁`, `A₃` and
`A₅`. `A₂` is holomorphic everywhere by the realization. The point input gives holomorphy of
`A₄` and `N_σ` at `s`, and the equality of the images of `A₂(s)` and `A₃(s)`. Combined with
`range E(s) = range A₂(s)`, the latter is the surjectivity of `A₃(s)` onto
`E(s)(I(J, s))`.

Nonvanishing of `N_σ(s)`. Suppose `N_σ(s) = 0`. For every `f`, `A₂(s) f` lies
in the range of `E(s)`, say `A₂(s) f = E(s) h`, and the factorization square gives
`A₄(s) f = N_σ(s) h = 0`. So `A₄(s) = 0`, and then `A₅(s) = A₄(s) ∘ A₁(s) = 0`,
which contradicts the nonvanishing of `N(σww', π', ·)` at `λ'(s)`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. See §I.1 (1), printed p. 607, for
the cocycle, §I.8, printed pp. 633–638, for the parameter maps, the realization, the Lemma
and its proof, and §I.10, Proposition, printed p. 639, for regularity and nonvanishing.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The retained source is `moeglin-waldspurger-1989-residual-spectrum` with
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
