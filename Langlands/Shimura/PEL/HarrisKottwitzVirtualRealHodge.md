# The real Hodge structure inside a regular centralizer

Write $M=K[\gamma]$, and let $j$ be the inclusion after extension from the rationals to the reals. A `RealHodgeFrame` consists of a square root $J$ of $-1$ in the real tensor algebra of $M$ and a unitary $u$ in the ambient real algebra satisfying $j(J)u=uJ_0$, where $J_0$ is the Kottwitz complex structure.

For a regular elliptic rational element in a division algebra, `nonempty_realHodgeFrame` constructs such a pair. Regularity gives semisimplicity in the real charts, and ellipticity gives the squared norms of the eigenvalues. The signature-preserving eigenframes assemble to a unitary $u$. In these coordinates the point is diagonal, as is $J_0$ in the original signature model. Thus $uJ_0u^{-1}$ commutes with the point. The regular centralizer calculation lifts it through $j$, whose injectivity also gives the square identity.

`RealHodgeFrame.positive` applies positivity of the original Hodge form at $xu$ and moves $u$ to the opposite argument by adjunction. This gives positivity with $j(J)$ at every nonzero $x$. For a CM section $\Phi$, `RealHodgeFrame.det` computes the determinant of $j(J)$ at $\tau$ as

$$(-i)^n(-1)^{n(\Phi\tau)}.$$

Conjugacy preserves the determinant and the diagonal chart has $n(\Phi\tau)$ copies of $i$, with the other entries equal to $-i$.
