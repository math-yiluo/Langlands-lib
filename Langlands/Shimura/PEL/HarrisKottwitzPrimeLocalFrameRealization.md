# Realizing the lattice of an away frame

`AwayFrame.LatticeRealization` records an abelian scheme and a prime-to-\(p\)
identification carrying its integral away Tate image at a geometric point to
the lattice transported by a Harris frame.

On a connected locally Noetherian test, `AwayFrame.nonempty_latticeRealization`
uses the finite étale quotient construction for a commensurable lattice. Local
projectivity supplies common affine neighborhoods of finite subsets of fibers.
Path invariance of the level orbit supplies loop invariance of the lattice
when the level stabilizes the reference lattice. The two commensurability
bounds provide the single prime-to-\(p\) index used in the quotient.

`AwayFrame.LatticeRealization.alongPathOfLattice` uses the same abelian scheme
and localized isomorphism at a second geometric point when its frame lattice
is the transported lattice. The theorem `rationalImage_alongPath` uses the
compatibility of integral-to-rational comparison and localized isomorphisms
with finite étale transport. The construction `alongPath` applies this result
to the lattices of two representatives of the same transported level orbit.

`AwayFrame.LatticeRealization.exists_actual_compare` compares two realizations
of the same lattice. The comparison and its inverse preserve the integral away
Tate images, so reflection from the Tate module makes the comparison an actual
isomorphism. These steps implement the away lattice part of the normalization
in Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2008),
Proposition 1.4.3.3.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
