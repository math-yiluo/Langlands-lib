# Jacobian in Cartan coordinates

`Langlands.RealReductive.CartanCoordinateJacobianStatement` gives the algebraic determinant formula for coordinates on a complexified Lie algebra $L$. Fix a Cartan root frame $b$ with a grading separating the root labels and zero. Let $a,p$ enumerate the negative and positive indices, each of size $n$, and $P$ project onto the negative part. Let $\mu_k$ be complex linear forms separating the center.

There is a basis $C$ beginning with the enumerated negative and positive vectors, and a choice $s$ of a root basis index or a functional index for each remaining coordinate. These choices work simultaneously for any endomorphisms $J,T$ with $T$ upper for the grading, scalars $d_k$, and functions $S_i,m_k$ on $L$ satisfying
$$S_i(z)=0,\qquad m_k(z)=d_k\mu_k(z)$$
on the center. Form the rows $q$ by taking

* the negative coordinates of $JPx$,
* the functions $S_i(x)$,
* the rows selected by $s$ from the diagonal of $T\operatorname{ad}(x-Px)$ and the functions $m_k(x)$.

Let $\delta$ consist of the diagonal entries of $T$ in $b$ and the scalars $d_k$, with the same indexing as the last selection. Then
$$\det(q_i(C_j))=\det(1+(J-1)P)\det(S_i(b_{p(j)}))\prod_k \delta_{s(k)}.$$

This is derived from the Cartan action on root spaces and a block determinant expansion. For applications to differentials the rows are linear, but their values on the indicated vectors and the restrictions on the center suffice for the formula.
