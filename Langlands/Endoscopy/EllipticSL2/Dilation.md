# Diagonal conjugation and Haar measure on SL₂

For $u\in F^\times$, `dilateEquiv u` is the continuous automorphism
$D_u$ of $G=\mathrm{SL}_2(F)$ given by conjugation by $\operatorname{diag}(u,1)$.
This is the change from the standard embedding to the [scaled one](Local.md)
used in the elliptic orbital difference of Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, pp. 58–59, (2.5.1).

`dilate_preserving` proves $D_{u*}\mu=\mu$ for every Haar measure $\mu$
on $G$ over a proper normed field of characteristic zero. Indeed $D_u^2$
is conjugation by $\operatorname{diag}(u,u^{-1})\in G$ and preserves
$\mu$ by [unimodularity](Haar.md). Haar uniqueness gives
$D_{u*}\mu=r\mu$ for a nonnegative scalar $r$. Pushing forward once more
and comparing Haar scalar factors gives $r^2=1$, hence $r=1$.

For the [group integral](GroupIntegral.md), `groupOrbit_dilate` therefore
gives $I(f\circ D_u,\delta)=I(f,D_u\delta)$ by changing variables.
`groupOrbit_dilate_sq` gives $I(f\circ D_u,D_u\delta)=I(f,\delta)$ by
conjugacy invariance. Both identities use the total Bochner integral.
