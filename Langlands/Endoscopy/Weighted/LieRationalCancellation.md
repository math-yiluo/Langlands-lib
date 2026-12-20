# Weighted cancellation on the rational Lie algebra

`GeometricLie.rationalStableOrbit x` consists of the base-field Lie vectors
whose extensions lie in the geometric orbit of the fixed point `x`.
`extend_mem_orbit_iff` identifies conjugacy by rational sections with
conjugacy of extensions by Galois-fixed geometric group points. In one
direction a rational conjugating element extends. In the other, the fixed
point descends by affine Galois descent, and injectivity of scalar extension
gives the equation over the base field. Thus `extend_representatives`
transports a complete family without repetitions to the fixed vectors in
the geometric orbit. Surjectivity here uses `GeometricLie.fixedEquiv`.

`LieIntegralChart.value_zero` applies this transport to a weighted sum `W`.
The integral uses `W.point c` and the rational orbit factor uses its image
under the supplied map `f` into the rational Lie algebra. That family of
images must represent the rational classes in `rationalStableOrbit x`.
For every integral torus point taking one image into the rational orbit of
another, the hypothesis `change` supplies `LieSumData.TermTransport` between
their integration data.

Lift an integral torus point with nontrivial character value to an adjoint
lift. `character_eq` identifies its multiplier. By `extend_conjugation` and
the orbit comparison, the permutation of classes used by
`LieSumData.value_zero` satisfies precisely the rational orbit condition
in `change`. Equality of the integral terms follows from `term_eq`, so the
weighted sum vanishes.

`ramified_value_zero` obtains the detecting integral point from
`exists_ne_one`. It requires trivial inertia on the pinning and ambient
lattice, the descended Tate character in matching coordinates, and an
inertia element whose inverse action on cocharacters cannot come from the
Weyl group of the dual centralizer. This last hypothesis is expressed for
every ambient Weyl element realizing the action.
