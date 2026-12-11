# The clopen locus of full levels that admit integral lifts

For an actual Harris tuple with an ordinary ordered full level, `fullLevelLiftLocus` is the union of the connected components where a geometric marking admits an integral lift. Connected components of a locally Noetherian scheme are open. A geometric point factors through the open subscheme of its component. The base-change equivalence for lifts and finite étale path transport within that component then show that every geometric point there admits a lift.

`range_subset_fullLevelLiftLocus_iff` tests membership of the image of a morphism by liftability at every geometric point of the pulled-back family. The proof uses an algebraic closure of each residue field to detect all underlying points. This locus implements the compatibility of the ordinary marking with the prime-to-\(p\) Tate frame in the comparison of moduli problems in Lan's thesis, §1.4.3.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
