# Positivity of a stable unit orbital integral

`StableUnitPositivityStatement` isolates the nonvanishing argument for
the transferred unit in Arthur, *A stable trace formula III*, §7,
Corollary 7.5, p. 115.

At a finite place of a number field use `LocalTestData` with trivial
central subgroup and open level. Take compatible quotient measures for
which the orbital integrals converge, a strongly regular point $t$ in
one component and a finite transversal of the rational orbits in its
geometric conjugacy class there. For a unit test $f$ the normalized stable
orbital integral at $t$ has strictly positive real part if and only if
the geometric class of $t$ meets the compact open level of that component.

This uses the positive discriminant weight multiplying the sum of
classical orbital integrals in `LocalTestData.Measures.stable`. With
trivial central subgroup the unit is the indicator of the level, so
there is no cancellation between rational orbits. The argument applies
to any open level in the local test data. For a hyperspecial level in
Corollary 7.5, the intersection assertion for bounded classes and the
transfer of the unit by the fundamental lemma are separate inputs.
