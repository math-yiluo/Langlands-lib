# Bounded conjugators from the coordinate projections of a split Cartan

`diagonalConjugatorBound` chooses a conjugator for a diagonal matrix by normalizing the columns of an existing conjugator. In each column it selects an entry of largest norm and scales the column to make that entry one. This leaves the conjugate of the diagonal matrix unchanged and bounds all entries of the new conjugator by one. Row `i` of the new inverse is the pivot row of the conjugated `i`-th coordinate projection. A bound on the entries of all these projections therefore bounds the inverse as well.

This is the split matrix linear algebra for a quantitative choice of conjugators. The norm on a matrix and its inverse agrees with the matrix size used by Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §2, in the setup for Theorem 18. With distinct eigenvalues the coordinate projections may be computed by Lagrange interpolation in the conjugated matrix.
