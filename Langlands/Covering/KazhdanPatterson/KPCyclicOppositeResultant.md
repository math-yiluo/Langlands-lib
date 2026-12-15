# Pairing conjugates in a cyclic resultant

Let $E/F$ be a cyclic extension of nonarchimedean local fields with compatible valuations, generator $\sigma$ and degree $d>0$. For $z\in\mathrm{GL}_m(E)$ write $r(i,j)$ for the resultant of the characteristic polynomials of $\sigma^i z$ and $\sigma^j z$. Let $C$ be `cyclicResultantProduct`, the product of $r(i,j)$ over $0\le i<j<d$. Use multiplicative valuation $v$ on $E$.

`EllipticStar.cyclicOppositeResultant` proves `EllipticStar.CyclicOppositeResultant`. There is a $w\in E$ such that
\[
 v(C)^2=v(N_{E/F}w)^2\left(\prod_{j\ne 0,\ j=-j}v(r(0,j))\right)^d,
\]
where the indices are taken modulo $d$ and the norm is viewed in $E$. This form of the pairing used in `CyclicInductionSign` retains the norm explicitly, allowing application to characters trivial on norms. It also permits zero resultants.

The valuations of the resultants are symmetric by the resultant swap law, and simultaneous cyclic translation preserves them by Galois invariance of the valuation. Squaring the product over $i<j$ gives the product over all ordered pairs of distinct indices. Every row has the same product as row zero. Pair the indices $j$ and $-j$ in that row. The paired entries give the square of the valuation of $w=\prod_{j<-j}r(0,j)$, with the inequality comparing representatives in $\{0,\ldots,d-1\}$. The remaining indices are precisely the nonzero self-inverse ones. Finally `val_norm_pow` computes the valuation of the norm by multiplying over the conjugates.
