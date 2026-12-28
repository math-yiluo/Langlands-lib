# Stable conjugacy on two fixed Cartans

Take a nonarchimedean local field $F$ of characteristic zero, an
algebraic closure $K$ and a kernel $P$ on $G$ satisfying `P.IsKernel`.
Let $x,y$ be regular rational Lie algebra points.

`StableGraphsStatement` gives a finite list of $F$-linear isomorphisms
$e_i\colon\mathfrak g_x\to\mathfrak g_y$. Each carries `P.dZ x` to
`P.dZ y` and agrees after scalar extension on all rational vectors
with the adjoint action of one element of $G(K)$.

For every $v\in\mathfrak g_x$ regular in the ambient Lie algebra, the
vectors $e_i(v)$ are pairwise distinct. They exhaust the intersection
of the stable class of $v$ with $\mathfrak g_y$.

This consequence of stable descent and finiteness of rational orbits
describes the stable identifications needed on the target side of
ordinary Lie transfer for AGIKMS, Appendix D.3, pp. 183–185.
