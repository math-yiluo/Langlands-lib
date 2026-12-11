# The finite marking of a normalized Harris tuple

The passage from a prime-to-\(p\) isogeny class to an integral lattice realization follows the comparison with ordinary full level in Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, Proposition 1.4.3.3. Pulling the given compatible frame back by the realizing isomorphism identifies the reference lattice with the actual away Tate group. The polarization normalization then supplies the integral twist. Pulling the level back by the same isomorphism preserves the class of the leveled tuple. The lattice identification computes the finite reductions of the pulled-back frame, which are the fibres of the ordinary ordered full level.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
