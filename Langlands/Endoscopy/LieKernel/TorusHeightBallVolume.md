# Polynomial growth of height balls in a regular centralizer

Let $F$ be a characteristic-zero nonarchimedean local field and $G$ an
affine group scheme locally of finite type over $F$. Take a regular
semisimple $x$ in the rational Lie algebra in the sense of `LieKernel.Regular`.
In particular an algebraic maximal torus represents its centralizer.
Write $T$ for the stabilizer of $x$ in $G(F)$ and fix any Haar measure $dt$
on $T$.

Given a closed immersion $\rho$ of $G$ into a general linear group with
nonempty finite matrix index set, write $\ell$ for
`HarishChandraSchwartz.rationalHeight` of $\rho$. It is the logarithm of
the largest absolute value among the entries of the matrix and its inverse,
with the residue-normalized absolute value on $F$.
`TorusHeightBallVolumeStatement` asserts that there are a real $A>0$ and a
natural number $d$ such that for every real $N\ge 0$,
$$
 dt\{t\in T:\ell(t)\le N\}\le A(N+1)^d .
$$
The left side uses `Measure.real`. The constants may depend on the point,
the representation and the choice of measure.

This is an auxiliary statement for truncating orbital integrals. The growth
bound is useful when comparing centralizer masses at different radii.
The intended mechanism is to cover the torus by translates of a compact
set indexed by cocharacters of its split component, then apply summability
of inverse powers of one plus the ambient height on uniformizer points.
This file states the bound.
