# Reciprocal labelling with a distinguished pair of even orthogonal axes

`EvenResidualDiagonalStatement` treats a complex invertible matrix $A$ of determinant $-1$ whose characteristic polynomial agrees with that of $A^{-1}$. Choose a finite set $s$ of nonzero integer lattice vectors, stable under negation, with cardinality equal to the matrix size. Distinguish any $a\in s$.

There is a unit-valued function $t$ on the lattice with $t(a)=1$ and $t(-b)=t(b)^{-1}$ for all $b$. In a triangularization indexed by $s$, the entry at $b$ is $t(b)$ except at $a$, where it is $-t(a)$. In particular $a$ and $-a$ receive $-1$ and $1$ respectively. The function $t$ only records reciprocal pairs. The assertion imposes no additivity on it.

This linear algebra input for AGIKMS v3, Appendix A.6, Lemma A.6.1 complements `ClassicalResidualDiagonalStatement` for determinant one. In the p-adic nonsplit even orthogonal application, $a$ is the positive axis exchanged with $-a$ by the diagram. The two exceptional eigenvalues account for the quadratic character in `EvenDiagonals` when it takes value $-1$. The archimedean case of Proposition 1.7.2 is treated separately.
