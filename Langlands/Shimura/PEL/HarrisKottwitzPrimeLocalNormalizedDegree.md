# Degree of a normalized Harris polarization

The integral away reference lattice carries the extended Harris trace form
with values in the integral away adeles. A frame and a realizing isomorphism
identify this lattice with the integral away Tate group of the realization.
The twist basis for a normalized polarization identifies its actual Weil
pairing with the reference form. The proof compares the forms in the
rational twist by using pullback of the rational Weil pairing, then uses
injectivity of the integral twist in its rationalization.

An integral inverse multiple of the polarization recovers its geometric
degree as the cardinality of the right radical of the reference form
reduced at that level. For two normalized realizations, the product of their
inverse levels is an inverse level for both. The resulting single radical
computes the degree for both realizations. This is the degree comparison
needed for the ordinary presentation in Lan, *Arithmetic Compactifications
of PEL-Type Shimura Varieties* (2008), Proposition 1.4.3.3.

The degree is locally constant and the dual abelian scheme is connected
over a connected test. The square-degree formula supplies a positive square
root, prime to \(p\), from any normalized realization. When degree one
already works for every realization, the common index is one.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
