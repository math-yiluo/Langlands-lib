# Linear principal series for the spherical cuspidal family

For each member of `KPSphericalCuspidalFamily` and each place $v$ outside
the test set, `KPSphericalCuspidalFamily.exists_principalSeries` gives an
ordered tuple of nonzero complex numbers with the prescribed unordered
Satake parameter at $v$. Their norms are weakly increasing. The entire
normalized upper Borel induction of the corresponding unramified characters
is irreducible and realizes the finite local component of the given
cuspidal realization.

The linear representation in the result is `kpCompletionPrincipalSeries`.
It uses `principalSeriesOfTuple` on the canonical p-adic field and pulls
the action back along the inverse comparison of completions. Its group
is thus the linear group occurring in the KP character identity.

## Proof

The local argument in `exists_ordered_series_equiv` extracts the
isomorphism used in the proof of
`BaseChange.WeylJacquet.borelJacquetMultiset_of_spherical_generic`.
Sorting by norm preserves the unordered parameter. Existence and uniqueness
of the spherical constituent give the original object as a subquotient of
this sorted series. Ordered spherical generation gives a surjective
intertwiner onto the object. Its Whittaker functional makes this map
injective by `orderedPrincipalSeries_quotient_injective`.

Choose a spectral presentation of the given cuspidal realization using
the attached spectral system. Away from the exceptional set its actual
local component is irreducible and admissible. Its spherical Hecke spectrum
gives the spherical constituent relation. Triviality on the split centre
gives a unitary central character, so `cuspidalUnitaryLocalGenericity` gives
genericity for a nontrivial unitary additive character. Apply the local
argument. Composing the resulting equivalence with the inclusion into the
full restriction gives a nonzero intertwiner. Its images generate the full
isotypic part by irreducibility of the global realization.

The maps on general linear groups induced by the two inverse field
isomorphisms compose to the identity. Surjectivity preserves irreducibility
and pulling back recovers the required local component. This result uses
no assertion about the irreducibility of a metic presentation and constructs
no covering representation.
