# Orbital measures for adelic similitude groups

`similitudeAdelicOrbitalMeasures` proves `SimilitudeAdelicOrbitalMeasures`.
It constructs quotient measures on the two norm-one groups for the centralizer
Haar families of `similitudeMeasuredCentralizers`. This is a measure-theoretic
step in the comparison of ordinary and twisted orbital integrals.

For each point of the full adelic group, its twisted centralizer is defined
by one equation. The joint infinite projection and all finite projections
commute with the twist and detect equality. Thus the centralizer is cut out
by the corresponding local centralizers. The finite-place orbital measures
supply right invariant Haar measures on these groups. At infinity the real
chart embeds the closed centralizer as a closed subgroup of the product of
an abelian scalar group with a compact group. The compact scalar neighborhood
argument of `SimilitudeRealOrbitalFactorsProof` gives right invariance there.
The Haar scalar factor for each right translation is therefore one.
`adelicSubgroupUnimodularity` now gives triviality of the modular character
of the full adelic centralizer.

The centralizer in the norm-one group identifies topologically with the
intersection of the full centralizer and the norm-one group. This intersection
is closed and normal in the full centralizer. The modular character restriction
formula gives triviality on the intersection and hence right invariance of
each prescribed Haar measure. The ambient right invariance comes from the
trace normalizations. The quotient measure existence theorem then produces
compatible measures at every point. Since the centralizer measures remain
unchanged, both transport assertions hold with the same witnesses as before.
