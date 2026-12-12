# Existence of normalized Kazhdan–Patterson intertwining operators

`kpNormalizedIntertwiningExistence` proves
`KPNormalizedIntertwiningExistenceStatement` for the Weil Hilbert symbol
cover and the rational splitting in that statement. For every additive
adelic Haar measure of covolume one it constructs a family with the
holomorphy and completed L-factor identity of
`IsKPNormalizedIntertwiningFamily`.

In ranks zero and one the Weyl element is the identity. Its integral is
section evaluation. The flat height is an entire function of the
parameter, and the inversion products are empty.

In higher rank, use a selected set containing all archimedean places and
the given finite tail of the star average. The star average right
translated by each finite grid lift is induced from the power-center
character. The joint archimedean jet continuation supplies the normalized
archimedean grid kernel. Its proof uses real cotangent normalization and
complex polar normalization along adjacent Weyl steps, with absolute
convergence and local covariance after integration at complementary
places. The measure-preserving comparison with the grid and the local
character presentations identify the value on the chamber with the
prescribed archimedean reciprocal denominator times the grid integral.

The finite grid has entire normalized local integrals. The product
formula for the grid gives the selected-place continuation, including
the covolume factors. The Euler factorization restores the full
intertwining integral. Star transfer gives scalar continuations for all
sections, using the torus comparison and factorizable sections.
`exists_isKPNormalizedIntertwiningFamily_of_flat` assembles these
scalar values into one normalized family by their agreement on
intersections of flat families.

The local composition, archimedean pole clearing and global
normalization are the steps in Kazhdan–Patterson, *Metaplectic forms*
(1984), Proposition I.2.3, Proposition I.6.1 and the global
intertwining argument on pp. 109–112.
