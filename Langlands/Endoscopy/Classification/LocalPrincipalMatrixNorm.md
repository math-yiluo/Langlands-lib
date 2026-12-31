# Matrix norms along rational block scalars

`MatrixNormRayStatement` supplies the two matrix computations in
`RationalChamberStatement` from ordinary and twisted block coordinates.
This is an internal reduction for the rational chamber conditions of
the principal Jacquet comparison in Xu, Appendix A, equation (A.1).

Take a topological group embedding into \(\mathrm{GL}_n(E)\) carrying
the radical into the block upper unipotent subgroup and the Levi into
the block diagonal subgroup. A nonempty family of topological field
embeddings \(E\to K\) gives the matrix coordinates. On rational Levi
points the prescribed geometric values must be the images of
`matrixArgument`. The ordinary choice uses \(x\) and requires trivial
ambient twist. The twisted choice uses \(x\tau(x)\) and requires the
ambient twist to be involutive.

Then `RadicalMatrices` holds. The relation with the radical action uses
one iterate for the ordinary choice and two for the twisted choice,
since the square of \(u\mapsto x\theta(u)x^{-1}\) is conjugation by
\(x\theta(x)\) in ambient coordinates.

Suppose a central Levi point \(z\) fixed by \(\tau\) has block scalar
entries \(c_l\). In every projection assume \(c_l\) in the ordinary
case, or \(c_l^2\) in the twisted case, maps to \(\pi^{2w_l}\). Then
translation by \(z^k\) multiplies the matrix values on the left by the
\(k\)-th power of the block scalar with entries \(\pi^{2w_l}\). The
embedding and the description of the geometric values on rational
points are hypotheses.
