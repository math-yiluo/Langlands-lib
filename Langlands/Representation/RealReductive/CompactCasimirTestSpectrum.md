# The compact-Casimir spectrum of a finite test orbit

The compact Casimir restricts to the finite-dimensional span of the
compact translates of a bi-\(K\)-finite test function. Its image in
\(L^2\) carries the inherited inner product, and integration by parts
shows that the restricted operator is symmetric. The finite-dimensional
spectral theorem gives an orthonormal eigenbasis and real eigenvalues.
Expanding the test vector in that basis gives a sum whose terms
are compact-Casimir eigenvectors or zero and lie in the same orbit
span.

`compactCasimirTestEigenspace` is the eigenspace on smooth tests for
a given real eigenvalue. The eigenspaces are independent, so
`compactCasimirTestEigenspaceSumEquiv` identifies their algebraic
direct sum with the range of their sum map. The eigenbasis expansion
puts every bi-\(K\)-finite test function in this range.
