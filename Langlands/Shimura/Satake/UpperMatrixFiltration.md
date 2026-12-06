# Upper triangular matrix filtration

`MatrixDepth d` describes families of matrices whose entries vanish whenever
the column index is less than the row index plus \(d\). It includes upper
triangular matrices at depth zero and strictly upper triangular matrices at
depth one. The product law for matrix entries adds depths, and depth \(n\)
forces an \(n\)-by-\(n\) matrix to vanish.

The difference of two upper triangular matrices controls the depth of the
difference of their powers. The proof uses the recurrence for the difference
of two successive powers. In particular the finite geometric sum is an inverse
to \(1-X\) for strictly upper triangular \(X\). Its difference from the identity
has depth one, and its change under a perturbation of \(X\) preserves the
perturbation's depth. These identities follow from the product law and the
finite geometric sum identity.
