# Lisse cohomology in the middle heart

Let $X$ be an irreducible affine scheme of finite type over a finite field
or its algebraic closure, smooth of relative dimension $d$. Assume $\ell$
is invertible on the base. For a locally free sheaf $M$ of condensed
$\overline{\mathbf Q}_\ell$-modules on the pro-étale site, `shiftedLisse`
is the single complex $M[d]$, in ordinary degree $-d$.

`LisseHeartStatement` says that $M[d]$ belongs to the middle heart and that
any object of this heart with locally free ordinary cohomology sheaves is
isomorphic in the bounded constructible category to such an $M[d]$. If the
object is simple, $M$ is `IrreducibleLisse`. In detail, $M$ is locally free
and nonzero, and every nonzero monomorphism from another locally free sheaf
into $M$ is an isomorphism. The simplicity assertion is one-way.

This internal formulation isolates the smooth affine calculation in the
description of simple objects in Beilinson, Bernstein and Deligne,
*Faisceaux pervers* (1982), 4.3.1–4, pp. 112–113. The ordinary lower bound
and the support bound for nonzero lisse cohomology force the degree $-d$.
Smooth orthogonality gives the other middle bound for the single complex.
For irreducibility, a lisse subsheaf and its lisse quotient can both be
placed in the heart in that same degree.
