# Integral Gram orders for the joint quadratic basis

For a rational determinant $g$, a Witt fraction $o$ and a splitting condition, `IndexedGram` requires both determinants to be nonzero and
$$
 v(g)=v(o)+2t
$$
for an integer $t$ that is even when the splitting condition fails. The rational determinant is mapped into the Witt fraction field before taking the order.

Given the geometric period index comparison, `WittQuadratic.indexedGram` proves this for the determinant of the averaged rational form in the joint field basis and the determinant of the corresponding pairing operator in a scalar-extended integral Dieudonné basis. Splitting means that Frobenius fixes the chosen quadratic embedding.

The proof takes an integral basis of the period lattice. After extension to the rationals, the regular period frame transports the joint field basis to a basis of the same space. The resulting equivalence of index sets reindexes the integral basis. Applying `PeriodIndex` in these bases gives nonvanishing and the order identity, with $t$ the order of the Betti transition determinant. Applying `bettiOrder` to the same bases gives evenness in the nonsplit case.
