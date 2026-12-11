# Ordinary presentations of principal Harris level

`HarrisKottwitzPrimeLocalDatum.PrincipalOrdinaryDatum` combines an ordinary
polarized abelian scheme with an actual compatible integer-order action and
an ordered full level. At each geometric point its marking must lift to an
integral away frame for the localized tuple. This condition supplies the
principal Harris orbit by reduction and finite étale path transport.

An ordinary isomorphism localizes with polarization scalar one and transports
the lifts. Conversely, over a connected base, an isomorphism of the localized
presentations respects their principal orbits. Integral Tate reflection gives
an actual isomorphism preserving the ordered torsion sections. The injectivity
of localization reflects equivariance, and the equal positive degrees of
the polarizations force equality in their common rational ray.

`PrincipalOrdinaryDatum.transport` carries a presentation along an ordinary
polarized isomorphism by conjugating the action. The scalar-one map of
localized tuples transports the integral marking lifts. The resulting
isomorphism of presentations is `PrincipalOrdinaryDatum.transportIso`.

For existence, take a frame representing the Harris level at a geometric
point. Realize its integral lattice, normalize the polarization, and descend
the ordered reduction to global torsion sections. The prescribed degree index
and the normalized integer-order action give an ordinary presentation.
Path transport propagates the integral lift and identifies the reconstructed
Harris level with the normalized level. These comparisons give an equivalence
of classes on connected locally Noetherian tests.

`PrincipalOrdinaryDatum.pullbackOver` pulls back the ordinary datum and
its integer-order action. The Tate comparison preserves the integral lifts
of the pulled-back marking, as expressed in
`hasIntegralFullLevelLift_pullback_iff`. Computing both principal orbits from
those lifts proves `toHarris_pullbackOver` on arbitrary locally Noetherian tests.

This is the principal-level comparison in K.-W. Lan,
*Arithmetic compactifications of PEL-type Shimura varieties* (2008),
Proposition 1.4.3.3, and R. Kottwitz, *Points on some Shimura varieties over
finite fields* (1992), §5. The integral lift condition expresses the marking
with respect to the reference lattice and form.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
