# Unitary semisimplicity on standard Levi subgroups

`standardLeviInverseTranspose` restricts the continuous automorphism of
`SimilitudeJacquet` to a standard Levi using its preservation of the block
conditions. It acts by inversion on the torus of diagonal matrices.

The unimodularity argument generalizes the modular character computation in
`SimilitudeStandardLeviHaarProof` to Iwasawa data admitting such an
automorphism. By invariance of the modular character under continuous
automorphisms, its value on each torus element equals its reciprocal and
is therefore one. Each element of the unipotent radical belongs to a
compact subgroup by the compact exhaustion hypothesis. The modular
character is trivial there and on the compact open level, so Iwasawa
decomposition gives triviality everywhere.

For the Levi matrix model the torus is commutative, the projection to it
is continuous and the Borel quotient is compact. With unimodularity and
compact exhaustion, `semisimple_principalSeries_of_unitary` from
`PrincipalSeriesSphericalSummand` now gives `UnitarySemisimple` for the
Levi, assuming that two is a unit in the multiplier algebra.
