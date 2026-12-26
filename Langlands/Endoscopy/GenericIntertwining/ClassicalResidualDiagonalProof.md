# Pairing a residual spectrum

`classicalResidualDiagonal` proves `ClassicalResidualDiagonalStatement`, a matrix lemma for the residual block in the p-adic application of AGIKMS v3, §1.7 and Appendix A.6, Lemma A.6.1. The archimedean application is separate.

Choose a triangular form $A=CUC^{-1}$ by `GLBlocks.triangular_form`. Its diagonal multiset $r$ has product one by the determinant formula. It is the multiset of roots of the characteristic polynomial, since that polynomial is invariant under conjugation and factors into the linear factors of the diagonal. The inverse triangular matrix has reciprocal diagonal entries, as follows by taking the diagonal of $UU^{-1}=1$. Applying the same polynomial computation to $A^{-1}$ and using the assumed equality of characteristic polynomials shows that inversion preserves $r$.

As long as the label set contains a nonzero vector $a$, it contains the distinct pair $a,-a$. The spectrum then contains a reciprocal pair. Indeed, a value distinct from its inverse can be taken together with that inverse. Otherwise all values are signs, since product one excludes zero. Among three signs two agree, and if there are only two entries their product is one. Remove the pair, retaining product one and inversion invariance. Strong induction assigns the remaining labels, after which we set the values at $a,-a$ to the removed pair. If only zero remains, product one forces its value to be one. Taking the function identically one in the base case also covers the empty label set.

Finally, equality of the two multisets gives equality of cardinalities in each fibre over a complex number. Combining bijections of these fibres gives the bijection from triangular indices to labels required by `ArtinBlocks.IndexedDiagonal`.
