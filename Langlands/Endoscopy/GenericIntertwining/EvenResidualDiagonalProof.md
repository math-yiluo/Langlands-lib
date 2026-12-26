# The exceptional pair in a residual spectrum of determinant minus one

`evenResidualDiagonal` proves `EvenResidualDiagonalStatement` for the nonsplit even orthogonal determinant calculation in AGIKMS v3, Appendix A.6, Lemma A.6.1. Its application here is p-adic. The archimedean case is separate.

Triangularize the general linear matrix using `GLBlocks.triangular_form`. The determinant gives the product of the diagonal multiset. The inverse triangular matrix has reciprocal entries on its diagonal, by reading the diagonal of the product with its inverse. Taking the roots of the two characteristic polynomials shows that inversion preserves the multiset, including multiplicities.

Keep the distinguished pair $p,-p$ until the end. If any other label $a$ remains, remove $a,-a$. There are at least three spectral entries before this removal. If some entry differs from its inverse, both belong to the multiset. Otherwise all entries are signs and two of the first three coincide, again giving a reciprocal pair. Removing that pair preserves inverse stability and product $-1$. Apply induction on the smaller set of labels, then extend the function by the two reciprocal entries at $a,-a$.

When only $p,-p$ remain, the two spectral entries cannot be exchanged by inversion, as their product is $-1$. Each is a sign and they differ. The constant function one gives exactly this multiset after inserting the minus sign at $p$. Finally the fibres of the triangular diagonal and the signed label function have equal cardinalities at each complex value, giving a bijection that realizes the desired labelling.
