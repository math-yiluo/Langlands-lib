# Proof for the pinned split groups

`matrixStabilizerUnimodular` is a public intermediate result. Let $b$ be an
invertible square matrix over a nonarchimedean local field of characteristic
zero with $b^{T}=\pm b$, let $G$ be any subgroup of the invertible matrices
lying between the determinant-one isometry group and the full isometry group
of $b$, and let $G$ act by conjugation on the skew matrices
$\{y : y^{T}b+by=0\}$. Then every left Haar measure on the stabilizer of a
skew matrix is right invariant. The hypotheses allow, for example, both the
special and the full orthogonal group of a symmetric Gram matrix of even size.

The proof equips matrices with the entrywise supremum norm for the
ultrametric norm on the local field, as in `MatrixModulusProof`. An isometry
of $b$ satisfies $(\det g)^2=1$, and continuity of the determinant excludes
determinant $-1$ in a neighborhood of the identity. Thus every such $G$ is
described near the identity by the equation $z^{T}bz=b$. The action by
conjugation on skew matrices is linear, the trace pairing separates matrices,
and transposition preserves the trace and reverses products. This supplies
the hypotheses of `traceStabilizerUnimodular` with $\sigma$ the transpose and
the trace of matrices.

`splitStabilizerUnimodular` proves `SplitStabilizerUnimodularStatement` by
applying the matrix result to the invertible split Gram matrices
`SplitBC.gram`, using `split_gram_transpose` for their signs and the
definitions of the two point groups `SplitBC.points`, their skew spaces
`SplitBC.lieSpace` and the conjugation actions `SplitBC.adjointAction`.
