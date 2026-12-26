# Separating the diagram contribution in a triangular basis

`quadraticRootBasis` proves `QuadraticRootBasisStatement`, a linear algebra step for the p-adic determinant calculation in AGIKMS v3, §1.7 and Appendix A.6, Lemma A.6.1. The archimedean application is separate.

Reindex the given triangular basis by the coroot fibre. Define $R(g)$ diagonally in this basis by the character $\eta(g)$ on marked indices and the trivial character elsewhere. This is a representation by the character law. It is locally constant since the continuous character takes only the values $1$ and $-1$, and hence is continuous for the finite-dimensional endomorphism topology.

Write $u,v$ for the vectors of an unmarked and a marked member of a two-element orbit, respectively. Take $u+v$ and $u-v$ for the new root vectors. They span both original vectors because their sum and difference recover $2u$ and $2v$. Keep the vector at each fixed index. These vectors span the space and have the cardinality of a basis, so they give a basis. An element outside the kernel of $\eta$ exchanges the two new vectors and acts by the prescribed sign on every fixed line. An element in the kernel fixes all the vectors.

Set $M=A R(w)$. Since $R(w)^2=1$, we have $A=M R(w)$. In the original triangular basis right multiplication by $R(w)$ scales each column by its character value, preserving upper triangularity and cancelling the character factor on the diagonal. This gives the torus weights for $M$ with the original indexing.
