# Signed Gram determinant and Witt index of the even orthogonal form

`Langlands.Endoscopy.EvenOrthogonal.geometry` proves
[`GeometryStatement`](EvenOrthogonalStatement.md) for every characteristic-zero
field $F$, every $m\ge 0$ and every $d\in F^\times$. We use the rational
coordinates $(u,v,x,y)$ of [the form](EvenOrthogonal.md), with $u,v\in F^m$
and $x,y\in F$. The proof works directly with the given pairing.

## Coordinate tests and determinant

Pairing a vector with the left and right coordinate vectors of the $i$-th
hyperbolic plane reads off $v_i$ and $u_i$, respectively. The two binary
coordinate vectors give $2x$ and $-2dy$. Thus a vector in the radical has
all coordinates zero since $2$ and $d$ are nonzero. This proves
`form_nondegenerate`.

For `signed_det_gram`, `planeIndex` labels each coordinate by its side in
`Fin 2` and its plane in `Option (Fin m)`. Reindexing both rows and columns
by this same equivalence leaves the determinant unchanged. Applying the
coordinate tests to basis vectors identifies the reindexed matrix with
`Matrix.blockDiagonal` of the following blocks.

$$B_{\mathrm{some}\ i}=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
B_{\mathrm{none}}=\begin{pmatrix}2&0\\0&-2d\end{pmatrix}.$$

`Matrix.det_blockDiagonal` and `Fintype.prod_option` give determinant
$(-4d)(-1)^m$. Multiplication by $(-1)^{m+1}$ gives $4d$.

## Maximal isotropic dimension

If $d$ is nonsquare, `leftMap` embeds $F^m$ by $u\mapsto(u,0,0,0)$.
The pairing vanishes on its image $L$. In any totally isotropic subspace
containing $L$, pairing with the left coordinate vectors forces $v=0$.
Pairing each vector with itself then gives $x^2=dy^2$. If $y\ne 0$,
then $d=(x/y)^2$, a contradiction. Hence $y=x=0$ and the subspace equals
$L$. By [`EpsilonHermitianForm.finrank_eq_wittIndex_of_maximal`](../../LinearAlgebra/EpsilonHermitian/Witt.md),
maximality by inclusion gives Witt index $\dim L=m$.

If $d=r^2$, `splitMap` embeds $F^{m+1}$ by $(u,t)\mapsto(u,0,rt,t)$.
The parameters can be recovered from the left hyperbolic coordinates and
$y$. The binary contribution to any pairing in the image is
$2(r^2-d)tt'=0$, so the index is at least $m+1$. For the reverse bound,
choose a totally isotropic $W$ attaining the Witt index using
`exists_isTotallyIsotropic_finrank_eq_wittIndex`. Then $W\subseteq W^\perp$
and nondegeneracy gives $\dim W+\dim W^\perp=2(m+1)$ by
`finrank_add_finrank_orthogonal`. Thus $\dim W\le m+1$.

At $m=0$ the hyperbolic product is empty. The two images above reduce to
the zero space and the line through $(r,1)$, respectively, yielding indices
$0$ and $1$ for the binary form.
