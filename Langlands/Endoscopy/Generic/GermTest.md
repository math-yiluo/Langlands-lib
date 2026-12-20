# Local germs and regular tests

`GermTestStatement` constructs the charts needed for `RegularTest` from
two local character germs over the same characteristic-zero
nonarchimedean field. The comparison is the one in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, §D.3, pp. 183–185. It takes place before
using either the packet character identity or genericity on a lower
packet.

`GermModel` uses a symmetric nondegenerate form and an additive Haar
measure in the Fourier transform. Each character has a local expansion
on all sufficiently small tests in a chart at the identity. Each
orbital distribution satisfies square homogeneity with the indicated
dimension, and the lower dimensions are strictly smaller than the regular
one. On the source, `Orbital` identifies the regular terms with integrals
on distinct orbits. Their nonzero measures have pushforwards finite on
compact sets.

`AtOrbit` gives isolation of the chosen point from the other supports,
the lattice comparison `WhittakerLattices` and multiplicity at most one
for each individual representation. These inputs are imposed at the
specified source orbit and at every target orbit. They do not assert
existence or uniqueness of a generic member in either family.

`GermComparison` specifies a common sequence $t_n$ tending to zero.
Each chart transports the square dilation by $t_n^2$, with the regular
homogeneity divided out. The two regular dimensions may differ.
The hypotheses include transfer for these charts, the Lie algebra
matching relation and its Fourier and regular orbital identities.
They also include the forms, Kottwitz comparisons and orbit normalization
used for the local sign. This statement does not prove these transfer
or normalization inputs.

The conclusion supplies two charts satisfying `Realized`, including
the expansion identities on contracting tests, independence of the
transformed source orbital integrals and the formulas for the regular
coefficients. `GermComparison.test` uses those very charts and the
given transfer to form `RegularTest` with the original field. The
regularity and right invariance of both Haar measures and the
sigma-compactness of the source group are explicit.
