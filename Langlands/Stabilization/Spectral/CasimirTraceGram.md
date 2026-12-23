# Cartan trace pairings with real weights

`CartanCasimir.RealWeights T` says that the eigenspaces of \(T\)
for real eigenvalues span the complex vector space. This condition
is useful for the matrices of cocharacter directions. The results
here concern arbitrary commuting families with that property.

`trace_posSemidef` proves positive semidefiniteness of the matrix
\((\operatorname{tr}(T_i T_j))_{ij}\) for a finite family of such
operators on a finite-dimensional complex vector space. To obtain a
common eigenbasis, first use independence of the maximal generalized
eigenspaces of a single operator. Under `RealWeights`, the generalized
eigenspace for a real eigenvalue coincides with its ordinary eigenspace,
and for a nonreal eigenvalue it is zero. Mathlib's simultaneous
generalized eigenspace decomposition for commuting operators now gives
a spanning set of common eigenvectors. Choose a basis from it and let
\(W_{ki}\) be the eigenvalue of \(T_i\) on basis vector \(k\).
Computing the diagonal of each product identifies the matrix with
\(W^*W\), since the eigenvalues are real.

`matrixTrace_posSemidef` transports this through the equivalence between
matrices and endomorphisms. If the entries of a Cartan Gram matrix are
a finite sum of these trace pairings with nonnegative coefficients,
`nonnegative_of_trace_sum` uses closure under scaling and addition and
then `nonnegative_of_gram` to deduce nonnegativity of the inverse form
on real covectors. The matrix dimensions may vary among summands.
