# Reciprocal labels for residual eigenvalues

`ClassicalResidualDiagonalStatement` is a matrix lemma for the residual standard parameter in the p-adic application of AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean application is separate.

Suppose an invertible complex matrix has determinant one and the same characteristic polynomial as its inverse. Let $s$ be a finite set of integral lattice vectors, stable under negation and with cardinality the dimension of the matrix. Then there is a function $t$ from the lattice to complex units, satisfying $t(0)=1$ and $t(-a)=t(a)^{-1}$, such that the entries $t(a)$ for $a\in s$ label the diagonal in a triangular form of the matrix. The bijection in `ArtinBlocks.IndexedDiagonal` retains eigenvalue multiplicities and does not prescribe their order.

For a split classical group the intended labels are the signed residual axes and, for an odd orthogonal dual, zero. The hypotheses capture the spectral consequences of an invariant nondegenerate form and trivial determinant. The function on the lattice is only required to respect negation. Values on axes can then be extended multiplicatively to a torus character.
