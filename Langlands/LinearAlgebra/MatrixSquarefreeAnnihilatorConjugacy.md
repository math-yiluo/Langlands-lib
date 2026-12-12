# Matrix conjugacy from a squarefree annihilating polynomial

The characteristic polynomial determines the conjugacy class when both
matrices are annihilated by a common squarefree polynomial. In that case the
bounded cyclic decomposition uses defining polynomials that divide the
annihilator. Apply the Chinese remainder theorem to split each defining
polynomial into its distinct monic irreducible factors. The product of all the
factors is the characteristic polynomial, so unique factorization determines
each factor's multiplicity. Reindexing by the multiset of factors gives
`PolynomialFactorModule` of the characteristic polynomial on both sides.
`matrixConj_of_squarefree_annihilator_of_charpoly_eq` then applies the same
polynomial-module conjugacy theorem.

This criterion supplies the residue-field conjugacy in Kazhdan's Lemma 3 in
the proof of Lemma 3.2 of *On lifting* (1984), pp. 226–227. A common order
exponent \(m\) prime to the residue characteristic gives the squarefree
annihilator \(X^m-1\).

The [squarefree characteristic polynomial case](MatrixSquarefreeCharpolyConjugacy.md)
uses the characteristic polynomial itself as the annihilator.
