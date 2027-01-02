# Proof of control of torus coordinates under conjugation

`torusConjugateLimit` uses `RegularSlice.diagonal_embedding` to put the
ambient group in a general linear group by a closed embedding, with the
given torus diagonal. The torus inclusion is itself a closed embedding
on rational points. It suffices to control diagonal matrices.

For $AX=XD$ with $D$ diagonal and $X$ invertible, column $i$ of $X$ is
a nonzero eigenvector of $A$ with eigenvalue $D_{ii}$. Use the supremum
norm on vectors and the maximum absolute row sum on matrices. Applying
`linfty_opNorm_mulVec` to this column gives $|D_{ii}|\leq\|A\|$.
Taking the supremum over $i$ gives $\|D\|\leq\|A\|$ by
`linfty_opNorm_diagonal`. Applying this estimate to $A-1$ and $D-1$ in `near_diagonal`
controls the distance to the identity independently of the conjugator.

The units topology is induced by a matrix and its inverse together.
`units_near` extracts a pair of matrix neighborhoods, and `near_gl`
applies the estimate to the conjugacy equation and its inverse. Pulling
back the resulting identity neighborhood along the ambient representation
proves the assertion.
