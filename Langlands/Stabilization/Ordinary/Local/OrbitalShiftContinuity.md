# Continuity of orbital integrals under small translations

`OrbitalShiftContinuityStatement` concerns every place of a number field,
every `LocalTestData` and every choice of `Measures` for which the ordinary
orbital integrals of tests converge absolutely. Fix a component, a strongly
regular point $a$ and a test $f$. On the **fixed** quotient of the point
group by the centralizer of $a$, the integral of
$$
x\longmapsto f(zx^{-1}ax)
$$
is continuous in $z$ at the identity. Neither pointwise nonvanishing of
the test space nor continuity of its elements is an extra hypothesis.
There is no assertion of continuity for an arbitrary variation of $a$ or
of the quotient measure.

This analytic input to `CentralOrbitalDetectionStatement` is motivated by
the regular-class comparisons in Arthur, *A stable trace formula III*, §3,
pp. 31 and 36–38. It follows from test regularity, propagation of
nonvanishing on each nonzero component and the domination of small
translates by finitely many tests. In particular, translates of the test
need not themselves be finite under the two compact actions.
