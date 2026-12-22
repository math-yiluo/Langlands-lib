# Spherical scalars in twisted coordinates

For a finite tame place $v$ and an adelic action $\pi$,
`HasScalarTwistedPower` tests the determinant-power subgroup of the local
twisted cover. The action is pulled back along the embedding at $v$, and
its fixed space is formed using the intersection of this subgroup with
the normalized split integral level.

`HasScalarFixedPairs.restrict_equiv` transports the test along a group
isomorphism preserving the subgroup, level and action. Lifting each element
of the old intersection back to the new one gives the inclusion of fixed
spaces used by `HasScalarFixedPairs.pullback`. For `traceLocalEquiv`,
comparison of the projections of the two local embeddings at the original
place shows that the linear coordinate agrees. Thus the determinant test
is preserved. `traceLocalEquiv_level` gives compatibility of levels.

`eventually_scalarTwistedPower` concerns an irreducible isometric action
on a nonzero complex Hilbert space with a genuine adelic factor, assuming
the cover degree is coprime to the rank of this factor. At almost every
finite place the level is open and `eventually_factor_fixed` gives a
nonzero fixed space. At such tame places `factor_place_bounds` supplies
scalar Hecke compression on the determinant-power subgroup. Pairing with
fixed vectors and changing coordinates gives the claimed local test.
