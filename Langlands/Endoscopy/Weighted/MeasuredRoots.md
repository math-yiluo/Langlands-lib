# Root grouping for a measured ordinary form

The shifted sums in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2, pp. 185–187 and the induction
calculation in II.1.7, pp. 199–203 motivate comparing two lists of roots
on the same interval. This module treats the case in which the first
list refines the second by repetitions of a direction. The projection of
roots from a larger center is a separate calculation.

## Signed coefficients

`BasisRestriction.RootGrouping` maps the indices of the first list to
those of the second, preserving the direction vector. Over a nonzero
direction the characters must agree and the final scale must be the sum
of the initial scales in the fiber. This includes the identity map
`RootGrouping.refl`.

`RootGrouping.coefficient` proves equality of the signed coefficients on
every flat. It groups the ordered tuples by `groupMoment`. Membership in
the flat is constant on each fiber. For a nonzero direction the common
logarithmic monomial factors out and the scales sum. A tuple containing
a zero direction is dependent and has Gram volume zero. The empty tuple
in degree zero has no such factor.

## Unit specialization

`MeasuredForm` realizes an ordinary form by `MeasuredIntervals.ordinary`
using the measure and twisted space of that form. It includes the point
and group topologies and nontriviality of the general position filter.
`MeasuredIntervals.realization` supplies such a realization for the form
constructed from the measured data. `MeasuredIntervals.presents` gives
its own projected test values as an example when the charts exist.

`Presents` asks for a grouping from the measured list to the prescribed
one, charts for the latter deformation and the ordinary integral formula
for each prescribed shifted value near the identity in general position.
The height orbit is fixed throughout. `HeightOrbit.ordinary_test_with`
uses the chart integrability estimate for the prescribed list. The
integrand for the ordinary test only uses the projected heights, so the
same estimate applies to the projected test defined using the measured
list. No comparison of the two modified weights is needed here.

`Presents.normalized` compares the two ordinary integrals on the common
orbit. Their eventual equality and the grouped coefficient identity
identify the measured sum on the basis element with the prescribed sum
near the identity. In characteristic zero under separation of constants,
`normalized_of_shifted` identifies the unshifted unit value with the
limit of this sum. The construction and the argument concern the unit
test. They impose no convergence on the extension to arbitrary functions.
