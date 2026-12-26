# Quotient measures for the component indices

J. Arthur, *A stable trace formula I. General expansions*, §1,
pp. 18–19, (1.4), compares a measured orbital integral with the
basis distribution by a ratio. For the unipotent calculation of §2,
pp. 30–34, the same rational class can occur with different choices
of representative. `UnipotentSeries.componentRatios` obtains the ratios
for the component indices from a series on the tagged rational labels.

For an element $x$ of a topological group and the conjugate $g^{-1}xg$,
`OrbitalLift.QuotientMeasure.move` pushes the measure forward by the
homeomorphism of centralizer quotients induced by left multiplication
by $g^{-1}$. This map commutes with right translations. The pushforward
is therefore right invariant and is again regular and nonzero. Pullback
identifies the two orbital integrands. `move_integrable` and `move_eval`
give convergence equivalence and equality of the integrals.

For equal tagged conjugacy classes, the tags first identify the two
components. The height correction at a set containing all infinite places
adjusts a conjugator by a central element to put it in the height domain.
The height-domain orbits thus agree, and `OrbitalRatio.of_class_eq`
transports a realization without any change to the ratio.

`componentLabel` embeds the rational conjugacy classes of one component
in the series via the inverse label equivalence. This supplies finiteness
on each component whenever the series index is finite. Both the series
representative and the representative in `UnipotentIndices.orbit` have
semisimple part one. Equality of the labels therefore identifies their
ordinary conjugacy classes. With `UnipotentBoundedStatement` for the
component lifts, `componentMeasure` gives a quotient measure realizing
precisely the ratio read from the series for that label.
