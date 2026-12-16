# Base change of sequential presentations: proof

This module proves `Langlands.IndSchemePresentation.BaseChangeStatement` as the
theorem `Langlands.IndSchemePresentation.baseChangeStatement`.

## Statement proved

For a ring map `k → k'` and a sequential presentation `P` of a functor `F` on
commutative `k`-algebras, the restriction `res k' ⋙ F` of `F` to commutative
`k'`-algebras (a `k'`-algebra `A` viewed as a `k`-algebra through `k → k' → A`)
has a sequential presentation `P'` whose `n`-th stage is the base change
`X_n ×_{Spec k} Spec k'` of the `n`-th stage `X_n` of `P`; the stages of `P'` are
projective, respectively locally of finite type and quasi-compact, over `Spec k'`
when those of `P` are over `Spec k`.

## Proof

Write `b : Spec k' → Spec k` for `Spec` of the algebra map.

- **Stages and transitions.** The stage `P'.X n` is `(Over.pullback b).obj (P.X n)`,
  the fibre product `X_n ×_{Spec k} Spec k'` over `Spec k'` through the second
  projection, and the transition is `(Over.pullback b).map (P.step n)`. The
  condition on the stages in the statement then holds with the identity
  isomorphism.
- **Closed transitions.** The base change of a closed immersion in the over
  category is a closed immersion (`MorphismProperty.overPullbackMap` for
  `IsClosedImmersion`, which is stable under base change).
- **Points.** For a `k'`-algebra `A`, a point `y : Spec A → X_n ×_{Spec k} Spec k'`
  over `Spec k'` gives the point `BaseChange.descend X_n A y`, the composite of
  `y` with the first projection, which is a point of `X_n` over `Spec k` of the
  `k`-algebra `A`; this uses that `Spec A → Spec k' → Spec k` is the structure map
  of `A` as a `k`-algebra (`BaseChange.spec_res_hom`). The point of `F` is
  `P.points n A (descend X_n A y)`.
- **Injectivity.** `descend` is injective (`BaseChange.descend_injective`): two
  points with the same first projection agree, since their second projections are
  both the structure map `Spec A → Spec k'`, by the universal property of the
  fibre product. Injectivity of `P.points` finishes.
- **Naturality and compatibility.** `descend` commutes with precomposition by
  `Spec` of a `k'`-algebra map (`BaseChange.descend_natural`) and with the
  transitions (`BaseChange.descend_step`); these combine with the naturality and
  compatibility of `P`.
- **Exhaustion.** A point `z` of `X_n` over `Spec k` of the `k`-algebra `A` lifts
  to `BaseChange.lift X_n A z = (z, structure map of A)` into the fibre product,
  and `descend` of this lift is `z` (`BaseChange.descend_lift`). Hence every
  element of `F(A)`, which lies in the image of some `P.points n`, lies in the
  image of `P'.points n`.
- **Projectivity.** Projective morphisms are stable under base change
  (`IsProjectiveMorphism.baseChange`), and the structure map of the new stage is
  the second projection, the base change of the structure map of `X_n`.
- **Finite type.** Locally of finite type and quasi-compact morphisms are stable
  under base change; the instances for `pullback.snd` give both.

## Provenance

The construction is the standard base change of an ind-scheme presented as an
increasing union of closed subschemes; it has no separate literature source.
