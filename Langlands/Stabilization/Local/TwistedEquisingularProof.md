# Equisingular support of common regular evaluations

`twistedEquisingular` proves
[TwistedEquisingularStatement](TwistedEquisingular.md). Let $p$ be a
regular Levi point with regular ambient image $j(p)$. Write $m:M\to G$
for the underlying Levi embedding.

## Factoring the full centralizer

In `factor`, `LeviCoordinates.exists_invariantCocharacter` gives a central
cocharacter $\psi$ of $M$ fixed by the twist and defining the parabolic
after composition with $m$. Centrality gives invariance under the twisted
adjoint action at $p$. The Levi square then gives invariance of
$m\circ\psi$ under the ambient twisted adjoint action at $j(p)$.

Take any model $i:Z\to G$ of the full regular twisted centralizer at
$j(p)$. Its representing property lifts $m\circ\psi$ to $Z$. Strong
regularity makes $Z$ commutative, so on every test scheme a point of
$Z$ commutes with the lifted cocharacter after any base change. Thus $i$
takes values in the centralizer of $m\circ\psi$. By
`LeviCoordinates.leviRepresents` the Levi embedding represents this
centralizer, giving the required morphism $k:Z\to M$ with $m\circ k=i$.

## The rational orbit and its orbital form

`regular_conj` applies `regular_of_geometric` from `GeometricWeightsProof`
to rational conjugation. Since `LeviCoordinates.j_conj` intertwines the
two conjugations, every point of the rational orbit of $p$ is regular in
both spaces. Applying the factorization at each such point and composing
with the identity component inclusion gives `orbit_class`.

By `sourceStabilityLaws` the normalized evaluation is geometric. A test
vanishing over the semisimple orbit vanishes at every conjugate of $p$,
using the identity as the commuting unipotent part. The character-weighted
integrand is then zero at every coset. This also holds when the definition
of `weightedOrbit` gives the zero function directly. The normalized
integral vanishes, which proves `orbit_support`.

Each common regular evaluation therefore belongs to the summand of
`equisingularSupport` indexed by its own rational orbit. Taking the
linear span gives the last inclusion.
