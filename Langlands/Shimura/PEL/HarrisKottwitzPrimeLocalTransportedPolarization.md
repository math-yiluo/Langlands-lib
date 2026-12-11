# Polarization on a Harris lattice realization

Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2008),
Proposition 1.4.3.3, transports a localized polarization to the abelian scheme
whose integral Tate module realizes the chosen lattice. The polarization is
then rescaled according to the integral Tate twist.

`LatticeRealization.transportedPolarization` pulls the localized polarization
back by the realizing isomorphism and its dual. Its rational away Weil pairing
is the original pairing evaluated on the images of both arguments. The proof
passes to rational Hom groups and applies functoriality of the Weil pairing.

`LatticeRealization.exists_actualPolarization_of_integral` takes a positive
prime-local unit whose rescaled pairing on the frame lattice has integral
values. The away Weil integrality criterion lifts the rescaled localized map
to an actual homomorphism. Positivity identifies it as a polarization, and
invertibility after prime localization gives its prime-to-`p` isogeny property.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
