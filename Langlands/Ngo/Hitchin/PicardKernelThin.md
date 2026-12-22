# Thinness of the stack kernel on a geometric curve

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §4.9.1 and (4.9.2), p. 69, treats the kernel $R_a$ of the
map of Picard stacks $P_a\to P_a^\flat$ as an affine algebraic group. A
groupoid can only be identified with a scheme if its objects have no
nontrivial automorphisms. In the proof of Proposition 4.8.2(1), p. 68,
Ngô uses that $J_a\to J_a^\flat$ is injective as a map of étale sheaves.
`PicardKernelThinStatement` states the corresponding property of the stack
kernel `picardKernelFiber` from `Langlands.Ngo.Hitchin.PicardKernel` on a
geometric curve.

## Statement

Let $X$ be smooth of relative dimension one over a field $k$, let $t$ be a
geometric point $\operatorname{Spec}\Omega\to\operatorname{Spec}k$ with
$\Omega$ algebraically closed, and let $X_\Omega$ be the family
`family X (Over.mk t)`. Let $j:J\to H$ be a map of commutative group
schemes on $X_\Omega$ with $J$ affine and smooth. Let $V\subseteq X_\Omega$
be an open over which the base change of $j$ is an isomorphism, and let $S$
be a finite set of $k$-maps $x:\operatorname{Spec}\Omega\to X$ such that
$x\in S$ exactly when the point `mark X x` of $X_\Omega$ lies outside $V$.
The hypotheses on $j$, $V$ and $S$ have the same form as those of
`HasPicardDiscProduct` in `Langlands.Ngo.Hitchin.CameralPicardDefect`.

The conclusion is that for every scheme $T$ over $\Omega$ and any two
objects $R, R'$ of `picardKernelFiber` of $j$ over $T$, regarded as a kernel
over $X_\Omega\to\operatorname{Spec}\Omega$, there is at most one arrow
$R\to R'$. This is the field `thin` of `PicardKernelRepresentation`.

The file states the result and does not prove it.

## Mathematical argument

An arrow of the fibre is an isomorphism of $J$-torsors on $X_T$ compatible
with the equivariant maps to $H$. Two such arrows differ by an automorphism
of $(P, a)$. Since $J$ is commutative, it is translation by a section $g$
of $J$, which can be computed after a flat cover $U\to X_T$ trivializing
$P$. Compatibility with $a$ gives $j(g)=1$, so $g$ is trivial over the
preimage of $V$, where $j$ is an isomorphism.

The complement of $V$ is closed. Since $\Omega$ is algebraically closed,
its closed points are the finitely many points `mark X x` for $x\in S$.
Every component of $X_\Omega$ has dimension one, so the complement contains
no generic point. As $X_\Omega$ is reduced and locally noetherian, $V$ is a
quasi-compact, schematically dense open. The map $U\to X_\Omega$ is flat,
so the preimage of $V$ in $U$ is schematically dense (Stacks Project,
Tag 081H). Since $J$ is separated, $g=1$. Separatedness of $X$ is not
needed.
