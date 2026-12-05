# Rational base change of vanishing cycles from the specialization cones

Let `f : X ⟶ Spec (endRing k)` be a chart over the end trait,
`r : endRing k →+* A₁` and `ι₁ : A₁ →+* endStrictRing k` with
`ι₁ ∘ r = endStrictRingHom k`, and `Λ` a commutative condensed coefficient
ring. The weak étaleness hypothesis
`StrictTraitGenericPointsWeaklyEtaleStatement` is assumed. Let `B` be a
family of complexes on `X` and `B₁` a family on the changed chart
`chartBaseChange r f`, indexed by the same category. Let `x₀` be a rational
point of the special fibre.

`isChartRationalBaseChange_of_chartCone`: let `S₀` be a system of vanishing
cycles on `f` whose maps and actions are transported from the specialization
cones. Given a natural isomorphism `κ` from the pullback of `B` to the
changed chart to `B₁`, the property `IsChartRationalBaseChange` of
`Langlands.Correspondence.Laumon.LocalFourierBaseChange` holds for `B`, `B₁`,
`S₀` and `x₀`.

The proof takes the following witnesses:

- the isomorphism `κ`;
- the system `S₁` of `exists_isSystem_chartCone` on the changed chart, whose
  maps and actions are again transported;
- the base changes `chartBaseChangeExchange` of the vanishing-cycles
  triangles of the members of `B`, which satisfy `IsChartBaseChangeExchange`
  by `isChartBaseChangeExchange_chartBaseChangeExchange`.

The three conditions at a geometric point `x₁` over the lift of `x₀` are
`isIso_chartRationalBaseChange`, `chartRationalBaseChange_naturality` and
`chartRationalBaseChange_galois` of
`Langlands.Correspondence.Laumon.ChartRationalBaseChange`. They are applied
with `apply_syntactic` of `Langlands.Tactic.ApplySyntactic`, which takes the
instance arguments from the goal.
