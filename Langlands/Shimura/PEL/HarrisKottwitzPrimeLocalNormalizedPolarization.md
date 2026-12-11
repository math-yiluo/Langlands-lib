# Integral polarization attached to a Harris away frame

Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2008),
Proposition 1.4.3.3, printed pp. 160–162, rescales the rational polarization
after realizing the away reference lattice in an abelian scheme.

The base-changed trace form takes integral away adelic values on the
reference lattice because its values on pairs from the integer lattice are
integers. At a geometric point of the prime-local base, all retained primes
are nonzero in the algebraically closed field, so the integral away Tate
twist has a basis. Relative to its rationalization, the frame's twist
isomorphism is multiplication by an away idele. The positive rational
normalization of the idele gives a basis of the integral twist. Evaluating
the pairing on a pair with reference value one identifies the scalar
uniquely.

The normalized pairing takes values in the integral twist on the transported
lattice. The integral-pairing criterion for a lattice realization therefore
produces an actual prime-to-\(p\) polarization, whose localized map is the
positive scalar multiple of the transported polarization.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
