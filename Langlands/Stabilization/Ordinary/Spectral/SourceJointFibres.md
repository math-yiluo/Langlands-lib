# Measured local fibres at the same height

This is an internal geometric step in the unstable product argument for
Arthur, *A stable trace formula III*, §5, Corollary 5.2(b), pp. 71–73.
It reduces the projection comparisons of `SourceJointSeparation` to sums
of ordinary orbital integrals and a local height condition.

For a `HaarFamily.Fibre`, `reading` sums the orbital integrals of its
representatives with their prescribed quotient measures. Suppose a
regular normalization and a Haar family satisfying `OnLifts` are given.
When the base point of the fibre occurs in the projection of a regular
stable class, `localValue_fibre` compares this sum with the one selected
by `ProjectionLifts` on the measured test space. The ratio in the identity
is a unit independent of the test. To prove this, first write the
projection integral of `RegularProjectionIntegrals` as the selected sum
times one character value. `factor_normalized` gives compatibility of the
quotient measures. Coherence of the selected representatives and freeness
of the central action give equality of their offsets. Thus the character
value factors out by `ordinaryValue_eq` and `local_value`. Comparing with
`HaarFamily.projection_sum` on the specified fibre gives the asserted unit.

`SameLevel` requires a representative stably related modulo the central
torus to the base point of the new fibre, in the given component, with
the same local height in the quotient by central heights. In
`replace_fibre` the original local points occur in a common stable class
and form a tuple in the height domain. Choose a measured fibre at each
of them by `fibre_of_occurs` and replace the indicated one. The new tuple
satisfies `FibreLevel` everywhere. By `fibre_domain` and
`jointFibre_iff_height` there is a regular stable class containing the new
points locally. At all unchanged places, `equal_of_common_point` identifies
the old and new projections. This argument uses coverage of the regular
images and inclusion of all infinite places.

`FibreRows` concerns one local test map, a window and a set of linear
forms. Each measured fibre over a point in a component indexed by a
global component must vanish on the window or agree there with a scalar
multiple of a specified form. In the latter case each specified form
must be realized up to a nonzero scalar on the full input space at the
same level. `FibreRows.separates` proves `Separates` from this condition
when the forms are fixed by the cut. Pick a representative of an orbit
of the given class and use surjectivity of the global component indices.
Apply the local comparisons, `replace_fibre` and the scalar comparison
above for the original and replacement fibres. The theorem leaves the
local identification with the specified forms as a hypothesis.
