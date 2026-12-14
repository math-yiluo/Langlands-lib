# Limits of conjugates on rank-two covers

`kpRankTwoConjugateLimit` proves `KPRankTwoConjugateLimitStatement`. Let $F$ be a nonarchimedean local field, $n$ nonzero in $F$, and $\pi$ the projection of a central cocycle extension of $\mathrm{GL}_2(F)$ by a commutative group killed by $n$, with a local splitting topology. Along any filter, if $x_i\to1$ in the extension and $\pi(g_ix_ig_i^{-1})$ converges in $\mathrm{GL}_2(F)$, then $g_ix_ig_i^{-1}$ converges in the extension. There is no bound on $g_i$.

## Proof

Cayley–Hamilton gives continuous scalar functions $a,b$ of the trace and determinant with $X^n=aI+bX$ and $b(2,1)=n$. Thus if $X_i$ is conjugate to a matrix tending to $I$ and $X_i^n$ converges, then $X_i$ converges. Indeed, the parameters converge to $(2,1)$, so one can eventually divide by $b$ and solve for $X_i$. Its limit has determinant one for a nontrivial filter.

The power map preserves the neighborhood filter at one on the base group, hence also on the extension by `LocalSplitData.powerMapOpenAtOne`. Refine to pairs $(i,y)$ with $y^n=x_i$ and $y\to1$. The first projection of this filter is the original filter, since the powers of every neighborhood of one contain another such neighborhood. Apply the matrix argument to $X=\pi(g_iyg_i^{-1})$. The conjugate of $x_i$ is the continuous $n$-th power lift of $X$ by `pow_eq_kpNthPowerLift`. Its convergence therefore descends to the original filter. The trivial filter case is immediate.

This internal consequence of [power lifts](KPSemisimpleLiftGeometry.md) and [local power openness](LocalPowerIndex.md) addresses degenerating conjugations in orbital transfer. Dividing by a fixed scalar lift first gives a family tending to one when the base powers coalesce and the chosen lifts converge to that scalar lift.
