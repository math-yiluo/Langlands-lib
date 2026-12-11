# Actual isomorphisms between integral presentations of principal level

`PrimeToPIso.exists_actualIso_of_principalOrbit` compares two integral lifts
of ordinary ordered full level over a connected locally Noetherian base. If a
prime-to-\(p\) isomorphism carries one lift to the principal congruence orbit
of the other, the underlying abelian schemes are actually isomorphic. Both
directions localize to the given isomorphism, and the actual isomorphism carries
the ordered torsion sections.

The orbit equality writes the two rational frame maps as translates by an
operator preserving the reference lattice and acting trivially on its
reduction. Lattice preservation identifies the two actual integral Tate
images. `Tate.exists_iso_of_away_images` then gives the actual isomorphism.
The translate has the same reduction, so evaluation of the actual Tate map
carries each ordered marking at the chosen geometric point. Restriction to
that point detects equality of the global torsion sections by
`Tate.levelSectionsEquiv`.

`PrimeToPIso.liftsFullLevel_awayFrameEquiv` transports an integral lift
along the localization of an actual isomorphism with polarization scalar
one. The inverse actual Tate map gives surjectivity on the integral
lattice. Scalar one preserves the Weil form with the same integral twist
basis, and torsion evaluation commutes with the Tate map.

This is the integral comparison in the passage to principal tame level
in K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
Ph.D. thesis, Harvard University, 2008, Proposition 1.4.3.3. The proof uses
actual torsion and integral Tate images over the test scheme.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
