# Invariant distributions under removal of nonelliptic classes

`KPTracePlace.removalDistribution` proves `RemovalDistributionStatement`.
Let $U$ be a clopen, conjugation- and scalar-invariant set of regular
semisimple nonelliptic elements. Suppose a pair of local tests has vanishing
regular nonelliptic orbital integrals on the linear group and vanishing good
regular nonelliptic orbital integrals on the cover. Zero the linear test
where the $n$th power lies in $U$ and the covering test where the projection
lies in $U$. Every conjugation-invariant distribution on the linear group
retains its value. On the cover the same assertion holds when both tests
are first averaged with the specified coefficient character by
`antiGenuineProjection`.

This local consequence of `KPTraceFiniteCut` and `KPGeometricDensity`
allows a test to vary with the finite classes removed while retaining the
values of invariant linear functionals, including ones given without a
character expansion.

For the covering group, consider a test with the stated orbital vanishing
that also vanishes pointwise above the regular elliptic set. Every coefficient
translate has zero good regular orbital integrals. In the elliptic case the
integrand vanishes identically, and in the nonelliptic case the assertion is
`HasVanishingNonEllipticCoverOrbitalIntegrals.coefficientTranslate`.
Linearity gives the same vanishing for the anti-genuine projection.
`kpMem_conjugationDifferenceSpan_iff_goodRegularOrbitalVanishing` now puts
this projection in the span of conjugation differences, which every
invariant distribution annihilates.

The linear argument uses the constant cocycle with coefficients in $\mu_1$.
Its projection is a group isomorphism whose inverse splits over the whole
group, so in the induced topology it is also a homeomorphism. Pull the test
back by the projection and push the distribution forward by the inverse.
`coverOrbitalIntegral_comp_projection` transports the vanishing condition,
and averaging over the trivial coefficient group fixes the test.

Finally, apply both arguments to the differences between the original and
cut tests. The nonelliptic vanishing survives subtraction by `vanishing_sub`.
Elliptic vanishing on the cover follows from the definition of $U$. On the
linear side it uses `kpTrace_elliptic_power`, since a regular semisimple
power of a regular elliptic element is elliptic.
