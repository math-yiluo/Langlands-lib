# Transporting reflection tests

In the reduction of the relative constant in Mœglin–Waldspurger I.6.3(13),
the local calculation at each reflection can use a chamber suited to
that reflection. This module explains how tests in changed coordinates
supply the tests required by the common model.

`WeylCup.Coordinates` is a degreewise bijective map of complexes with
the regularity predicates dropped by restriction along the identity.
`CupChange` requires such maps on the geometric, dual and logarithm
complexes. Exponentiation must commute with the maps and the two period
evaluations must agree on corresponding periods and geometric arguments.

`CupChange.reflection` starts with a reflection test in the changed
coordinates after arbitrary geometric and dual boundary shifts. It
assumes regularity of every boundary translate of each original cochain
and of the cubes of the dual translates. Two successive boundaries on
each side combine and pull back along the degree-zero bijection. The
cycle laws descend by injectivity and the supplied regularity.

The proof of `CupChange.descent` treats all alternatives in the test.
Point norms and full reflection norms pull back by choosing preimages
of the norm witnesses. For logarithmic supports, take subgroup preimages,
lift the logarithms by surjectivity and use compatibility of the period
evaluations to verify both annihilation conditions. The same argument
works for the cube because the maps preserve powers. For a single-period
test, pull back the logarithm at the reflection and form its norm. This
norm is a period by injectivity on the dual torus. Its evaluation on
the geometric lifts agrees with the evaluation in the changed coordinates.
