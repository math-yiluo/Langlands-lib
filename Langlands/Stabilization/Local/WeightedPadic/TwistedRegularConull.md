# Strong regularity almost everywhere and Weyl vanishing

In `Langlands.Stabilization.Local.WeightedPadic.TraceCriterion`,
`RegularConull` says that for every `SourceSpace` over a characteristic
zero nonarchimedean local field in `Type`, almost every point with respect
to its Haar measure `M.D.dg` admits a `RegularModel M.α`. This model includes
twisted semisimplicity, a smooth affine model of the full fixed subgroup,
commutativity of that group and a torus as its identity component. No
assumption on the admissibility of the twisting character is needed.

`WeylOfRegularConull` says that `RegularConull` implies `Weyl` of
`TemperedTraceInputs`. Thus an integrable complex function integrates to
zero if its unweighted orbital integrals multiplied by the square root
discriminant vanish on every strongly regular point. The orbit measures
are those supplied by the source for the full stabilizers.

## Origin of the two statements

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§4.1, pp. 102–103, describes the strongly regular set and a Weyl formula
integrating on that set. `RegularConull` isolates the geometric measure
property needed here. In the usual algebraic description, it suffices to
exhibit a dense open subscheme of strongly regular points and to prove
Haar nullity of its complement on rational points.

The implication is a separate measure-theoretic reduction. A closed orbit
can be cut by an open set meeting just one orbit of a fixed compact open
subgroup within it. A countable basis allows a measurable choice of such a
piece. Averaging over the subgroup and applying Fubini can then compare
vanishing on orbits with vanishing of the ambient integral. This approach
needs neither a parametrization by tori nor the coefficients of the Weyl
formula. This module states the implication and the conullness property.
