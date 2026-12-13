# The adjoint characteristic polynomial in split triple coordinates

This is the linear algebra for the rank-one discriminant in the comparison of Cartan germs at a real wall. It uses the coordinates of `Sl2InvariantFormCoordinates` and `RealCartanRankOneCoordinates`.

For an $\mathfrak{sl}_2$ triple $H,E,F$ write $X=uE+vF+yH$, with $q=uv+y^2$. Expanding the bracket in the ordered basis $E,F,H$ gives the matrix `rankOneAdjointMatrix`
$$
\begin{pmatrix}2y&0&-2u\\0&-2y&2v\\-v&u&0\end{pmatrix}.
$$
Its characteristic polynomial is $T^3-4qT$ by the three by three determinant formula.

`rankOneAdjointMatrix_discriminant` treats a linear endomorphism identified in given coordinates with this matrix and a zero block on a space $Z$. With $n=\dim Z+1$, the coefficient of degree $n$ in the characteristic polynomial is $-4q$ by the product formula. Suppose $q\ne0$. The kernel contains the central summand and the nonzero vector $(u,v,y)$ in the second summand. Thus it has dimension at least $n$. The generalized zero eigenspace has dimension equal to the least exponent with nonzero coefficient, at most $n$. It follows that the kernel has dimension $n$ and equals this generalized eigenspace. If an image vector lies in the kernel, its preimage is killed by the square of the endomorphism and hence already lies in the kernel. This gives disjointness, and rank-nullity supplies complementarity.
