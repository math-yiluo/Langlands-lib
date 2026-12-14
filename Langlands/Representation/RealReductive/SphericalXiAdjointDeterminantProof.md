# Bounding affine determinants by the expanding eigenvalues

The proof of `sphericalXiAdjointDeterminant` adapts the root basis argument
of `SphericalXiDiscriminant` and allows two matrices of coefficients.
For continuous matrix families $P,Q,D$ on a compact space and positive
numbers $t_j$, put $s_j=\max(1,t_j)$. Column $j$ of
$P+Q\operatorname{diag}(t)$ divided by $s_j$ is a combination of the
corresponding columns of $P,Q$ with coefficients $1/s_j,t_j/s_j\in[0,1]$.
The determinant of this normalized matrix times $\det D$ is bounded in
modulus by compactness, allowing the two coefficient vectors to vary
independently over the unit cube. Restoring the columns costs $\prod_j s_j$.

Write $g=k\exp(H)l$ by the positive Cartan chamber theorem. Let $a$ be the
specified basis and $f$ a basis diagonalizing the split factor. Write
$M_{ab}(x)$ for the adjoint matrix from basis $b$ to basis $a$. Apply the
column bound with
$$
 P=U M_{af}(l^{-1}),\qquad Q=V M_{af}(k),\qquad D=M_{fa}(l).
$$
The product $(P+Q\operatorname{diag}(t))D$ equals $U+V M_{aa}(g)$ when
$t$ lists the eigenvalues on $f$. All parameters other than $H$ vary in
compact spaces, and the adjoint matrix entries are continuous.

The adapted basis combines positive root vectors, a basis of the zero
space and the dagger images of the positive root vectors. The eigenvalues
are $e^{\alpha_j(H)}$, ones, and $e^{-\alpha_j(H)}$. Thus the column
factor is $e^{2\rho(H)}$. Taking its square root and using the chamber
estimate for $\Xi$ cancels $e^{\rho(H)}$. Compact invariance of $\Xi$ and
of Cartan length gives the stated polynomial estimate. The proof adds one
to the resulting coefficient to ensure strict positivity.
