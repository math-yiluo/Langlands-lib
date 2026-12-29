# Which orbits detect an induced distribution?

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.1, pp. 119–120 and II.1.7, pp. 199–203 motivate the use of
geometric distributions and induction through a Levi. This module uses
`OrbitalBasis` to determine the smallest selection of basis elements
needed for detection in `PointDetection`.

## Orbit coordinates

For a unitary character, `PointMeasures.orbitSupport` is the finite support
of the coordinate vector in the basis of the geometric dual indexed by
relevant rational orbits. This is a set of indices. The topological
support of each orbital integral can include boundary orbits as well.

`mem_span_basic` transports the basis criterion for membership in a span
through the inclusion of the geometric dual into the whole dual. For any
invariant set of points, `select_invariant` takes the fixed representative
of each relevant orbit meeting it. Applied to an entire semisimple fiber,
this selection gives coverage of the fiber by `valueCoverage`, and hence
`support_fiber` by local spanning. For a distribution concentrated on an
invariant part of the fiber in the integral sense of `OrbitConcentration`,
`support_of_concentrated` uses `span_of_representatives` to obtain the
corresponding sharper bound.

## Detection and induction

`ConstantTermRows.inducedSupport` applies these coordinates after induction.
Localization puts the induced distribution in the fiber over the image
class. If a set of distributions contains the basic values at every index
in this support, `detected_of_support` puts the distribution in the span
of the selected point values in that fiber and applies the test criterion
`detected_iff`. Conversely, for a selection consisting of the basic values
on some subset of indices, detection implies membership in their span.
Thus `detected_basic_iff` characterizes all detecting selections of basis
elements by inclusion of the nonzero coordinates.

The span of a fixed selection is unchanged when the measures defining the
basis change, by proportionality on each orbit. Scaling the initial
distribution can only shrink the support after induction. Applying this
in both directions to two measures at points in the same relevant orbit
proves `inducedSupport_eq` for unitary characters at both ends.

For an independent geometric bound, `selection_of_radical` takes a
parabolic test formula and a principal open in radical coordinates landing
in an invariant set of points in the indicated fiber. It supplies the
representative condition of `OnInducedOrbits` using invariance alone.
The detection theorem for that condition and `detected_basic_iff` show in
`support_of_radical` that every contributing orbit has its representative
in the given set. The result only asserts containment and allows zero
coefficients on orbits in that set.
