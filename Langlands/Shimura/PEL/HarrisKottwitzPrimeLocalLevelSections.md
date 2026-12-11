# Global torsion marking of a realized principal Harris level

The finite marking in Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.4.3.3, is obtained by reducing the adelic marking on a lattice realization. Here `LatticeRealization.principalSections` descends the reduction of the reference lattice by applying the fixed-point equivalence for global torsion sections. Path transport in a principal orbit fixes the finite marking along loops, so the resulting sections evaluate to the geometric reduction at the base point.

The restriction theorem along a path compares the sections with any frame in the orbit at the endpoint. It uses transport for global torsion sections and compatibility of the geometric reduction with the transported lattice realization.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
