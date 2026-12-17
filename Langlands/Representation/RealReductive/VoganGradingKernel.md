# Comparing adjoint multiplicities by the Cartan involution

For a compact Lie algebra element $x$ and $r\in\mathbb R$, let $E$ and $F$ be
the $r$-eigenspaces of $\operatorname{ad}(x)$ in the full and compact
complexified Lie algebras respectively. Suppose $H$ commutes with $x$ and
$\theta H=-H$ for the Cartan involution $\theta$.

`compactProjection` takes $y$ to $y+\theta y$. Since $\theta x=x$, this
sends $E$ to $F$. By Jacobi, $[H,-]$ preserves $E$, so `gradingPair` can take
the compact projections of both $y$ and $[H,y]$ in $F\times F$.
`gradingPair_ker` shows that a vector in the kernel satisfies $\theta y=-y$
and $[H,y]=0$. Indeed, the first condition forces $[H,y]$ to be fixed, so
its compact projection is twice that bracket.

`adMultiplicity_le_of_kernel` proves $\dim E\le 2\dim F+n$ whenever the
vectors in $E$ satisfying these two conditions lie in a specified subspace
of dimension at most $n$. The proof embeds the kernel into this subspace
and uses rank-nullity. This is an internal linear algebra argument for the
multiplicity hypothesis of `IsRealAdBasis.half_sub_le`.
