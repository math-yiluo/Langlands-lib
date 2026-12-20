# The trace character in split types B and C

`Langlands.Endoscopy.SplitBC.splitPinned` proves `SplitPinnedStatement`. This
is a matrix calculation for the Whittaker normalization of AGIKMS,
[Appendix D.3 and D.5](https://arxiv.org/abs/2410.13504v3), with the ordinary
trace pairing over a field of characteristic zero.

Let $J$ be the Gram matrix. The result `splitRegular` provides a rational
torus element taking the sum of the negative simple vectors to
$Y=\sum_i t_i^{-1}Y_i$, where $t_i$ pairs the positive and negative
simple vectors. Since $J^2$ is scalar with value $1$ or $-1$, transposition
preserves the infinitesimal isometry condition. Thus the lower triangular
sum $Y$ satisfies it as well. Transposing reduces nilpotence to the fact
that a strictly upper triangular matrix to the power $k$ has zero entries
at all positions less than $k$ steps above the diagonal.

Now suppose $X$ is strictly upper triangular and $X^t J + J X = 0$. At the
position with row the next column of the simple vector and column the
reflection of its row, the equation gives opposite values at the two
reflected positions of $X$. The last symplectic simple vector has just one
position and needs no such relation. Taking the trace against $Y_i$ thus
gives twice the simple coordinate for an interior root, the coordinate
itself for the last symplectic root and four times the coordinate for the
last odd orthogonal root, whose negative vector has an extra factor of two.
These factors cancel $t_i$ in each summand.

The finite exponential satisfies $\exp(X)^t J = J\exp(-X)$ by moving $J$
through each power. Inverting the exponential therefore proves the group
isometry equation. The entry bound on powers gives upper triangularity,
ones on the diagonal and the original entries of $X$ on the first
superdiagonal. This proves the determinant condition and identifies the
sum used by `whittaker_val` with $\operatorname{tr}(XY)$. Applying the
given additive character finishes the proof.
