# Irreducible induction of the collected terminal factors

`HasKPIrreducibleInducedProductOfWeakClass` asserts that in a given
ambient rank there exists a normalized induced product of a specified
positive number of irreducible genuine factors, all of the prescribed
weak class, whose induced representation is irreducible. The witnesses
include the block shape, the factors and the ambient central character.

`exists_irreducibleInducedProduct_terminalBlock` works with the
Kazhdan–Patterson product calculus. It starts with an irreducible
normalized induction from a nonempty source Levi. Each source block
has room for a terminal piece of width \(d>0\), and their remaining
prefixes have positive total rank. The source induction has a weak
cuspidal support with a least scalar cut of rank \(kd\), where \(k\)
is the number of source blocks. The least part of the cut has
cardinality \(k\). The source refinement Jacquet module has a genuine
metaplectic tensor realization with irreducible factors and with the
prescribed weak class on the terminal pieces.

The proof applies `exists_genuineTensor_terminalBlockGeometricPiece`
to obtain a fine tensor whose relative induction is irreducible.
It realizes the fine factors of each collected block as a genuine
metaplectic tensor with an ambient central character.
`refinedPowerCentralCompatible_of_flatten` supplies the compatibility
for `isIrreducible_blockInduction_of_refinedInduction`. The normalized
induction of the right block tensor gives the witness of rank \(kd\).
That block has one factor for each source block, and transport from
the fine shape gives the prescribed weak class for every factor.

`HasKPIrreducibleInducedProductOfWeakClass.isIrreducible` compares
any other realized normalized product in the same positive rank
with the witness, assuming the same number of irreducible factors
in the prescribed weak class. The class determines each factor
rank, so the two shapes agree. The proof uses
`kpInduced_weaklyEquivalent_of_weakBlockEquivalence` to compare the
products at their respective central characters and transfers
irreducibility along the resulting weak equivalence.
