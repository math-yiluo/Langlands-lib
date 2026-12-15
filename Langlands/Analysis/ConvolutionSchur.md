# Schur's lemma for differentiated convolution operators

Let $\pi$ be a topologically irreducible unitary action on a complex Hilbert space $E$. Suppose a family of bounded operators $T_k$ and a map $D$ on the indices satisfy

$$T_{Dk}\pi(g)T_l=T_k\pi(g)T_{Dl}$$

for all $k,l,g$. Then `exists_convolution_scalar` gives a single complex number $s$ with $T_{Dk}=sT_k$ for every $k$. The motivating case is convolution by test kernels and the operation on kernels induced by a central differential operator. The proof uses only the displayed identity. `exists_convolution_scalar_on` applies this result on a closed irreducible invariant summand preserved by the operators.

The argument adapts the projection method for coefficient graphs in `UnitaryHilbertSquareIntegrability`. In $E\oplus E$ consider `convolutionRelation`, the subspace of pairs $(x,y)$ satisfying $T_{Dk}\pi(g)x=T_k\pi(g)y$ for all $k,g$. It is closed as an intersection of kernels, and the diagonal action preserves it. Its orthogonal projection $P$ thus commutes with the diagonal action. Both coordinates of $P(x,0)$ are bounded intertwiners, so the unitary Schur lemma gives $P(x,0)=(ax,bx)$.

For $a\ne 0$, the relation at the identity gives the result with $s=b/a$. If $a=0$, the inner product of $(x,0)$ with its projection vanishes, forcing the projection to vanish. Every pair in the relation then has zero first coordinate. The assumed identity puts $(T_l x,T_{Dl}x)$ in this relation, so in particular $T_{Dk}x=0$ by taking $l=Dk$. We may take $s=0$.
