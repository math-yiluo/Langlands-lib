# Compact cosets for twisted binary orbits

The calculation is an elementary specialization of twisted conjugation and the compatible quotient measure in `BinaryRealization`. For a diagonal lift $\delta_s=\mathrm{diag}(s,1)$, let $S_s$ be its twisted centralizer, and let $K=\mathrm{GL}_2(\mathcal O)$. The pinned twist multiplies a matrix by its inverse determinant. Thus twisted conjugation by $x$ multiplies trace by $\det(x)^{-1}$. As $s^2\ne1$, the trace $s+1$ is nonzero. Consequently $S_s$ commutes with $\delta_s$, and hence also with $e_s=\mathrm{diag}(1,s)$. It contains every $\mathrm{diag}(a,a^{-1})$.

The two relevant cosets are $e_r K$ for $r=1,s$. In either case the conjugate intersection in `QuotientIntegration.measureReal_conjugateIntersection_mul_cosetImage` is exactly $S_s\cap K$. Left invariance on the ambient group and the prescribed centralizer volume therefore give
$$
 D.\mathrm{volume}\cdot \nu_s(\mathrm{image}(e_r K))=\mu(K).
$$
Here and below volumes in scalar identities are real volumes.

Let $P$ be a subset of the punctured open unit ball. Suppose a twisted $K$-invariant test has value $z$ at an upper triangular matrix with diagonal $(a,b)$ and upper right entry $w$ when $w$ is integral and either $b$ is a unit and $a/b\in P$, or $a$ is a unit and $b/a\in P$. Its other triangular values are zero. Iwasawa decomposition and left multiplication by a determinant-one diagonal give orbit representatives $x=\left(\begin{smallmatrix}1&w\\0&d\end{smallmatrix}\right)$ up to right translation by $K$. Twisting gives diagonal $(s/d,1/d)$ and upper right entry $(s/d-1/d)w$. In either nonzero case the coefficient of $w$ has valuation one. Hence $w$ is integral, and $d/r$ is a unit for $r=1$ if $s\in P$, or $r=s$ if $s^{-1}\in P$. This places $x$ in $e_rK$. Conversely each indicated image carries the constant value $z$, by evaluation on its representative. The two conditions are disjoint. Integrating the resulting single indicator proves `orbit_integral`, with the centralizer volume on the left and $\mu(K)$ times the indicated value on the right.
