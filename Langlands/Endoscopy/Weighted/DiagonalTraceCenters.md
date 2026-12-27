# Centre indices in the fine trace of a finite diagonal lift

Fix a root induction with endoscopic Levi $(\rho,S)$ and original Levi
$(\sigma,M)$, and a finite diagonal lift $U$ with monodromy action
$\delta$. Write $W$ for the complex dual torus fixed by $\delta$, $Z'$
for the fixed endoscopic Levi centre and $Z$ for the fixed original
Levi centre. Thus $Z\subseteq Z'\subseteq W$.

Inside $W$, imposing triviality on the $M$-coroots cuts out $Z$.
Indeed it already gives membership in $Z'$ by `global_center`. On such
a point the Weyl twist between $\rho$ and $\sigma$ acts trivially, so
$\rho$-invariance implies $\sigma$-invariance. The converse follows from
the inclusions and the defining coroot conditions.

Let $N=W^0$ (`neutral`). Since the $M$-coroots and hence also the
$S$-coroots have degree zero, `dualNeutral_center` now gives
$N=Z^0=(Z')^0$. The character maps `fineCharacter` and `fineCenter`
have kernel $N$ inside their respective domains, by the kernel of
`fixedComponent` and injectivity of `globalDuality`. The index $[W:N]$
equals the order $b$ of the kernel of `globalDegree`, since that kernel
and the monodromy degree kernel both equal the torsion in the
cocharacter coinvariants. This order is positive.

For any system of Levi cuts with the centre product and finiteness
properties of `Cuts.Centers`, `traceCenters` uses $W$ and two copies
of $N$ for `EndoscopicLifts.TraceCenters` at each cut. Its index identity
`traceCenters_ratio` specializes `TraceCenters.ratio` to
$$
[Z:N]^{-1}[Z':N]/b=\mathrm{leviIndex}/b.
$$
This computes the centre factor of the comparison.
