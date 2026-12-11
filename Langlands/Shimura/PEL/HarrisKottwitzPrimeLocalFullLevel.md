# Ordered full level on a principal Harris lattice realization

The passage from a principal adelic level to an ordered finite level follows the lattice realization in Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.4.3.3. The sections are the images of the standard coordinate vectors under the residue-coordinate identification and the global torsion marking.

At the chosen geometric point, restriction identifies this tuple with the basis obtained from `levelReductionEquiv`. At any geometric point of the connected test, transport along a finite étale path carries this basis to the evaluation of the same global sections. The transport is additive, hence linear over \(\mathbb Z/m\mathbb Z\), so the tuple is a full level in the ordinary polarized abelian moduli sense.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
