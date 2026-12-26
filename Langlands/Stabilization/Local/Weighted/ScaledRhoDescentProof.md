# Proof of descent by integral selection

`scaledRhoDescent` proves `ScaledRhoDescent`, stated in
`Langlands.Stabilization.Local.Weighted.ScaledRhoDescentStatement`. It is
the finite descent step of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.8(8)–(10), pp. 207–208. As on
the statement page, $T$ is the set of scaled roots at the Levi $M$,
$a$ is the space of the larger Levi $L$, $T'$ is the set of nonzero
projections of $T$ to $a$ and $r$ sums the projected coefficients
$\rho$ over each fibre.

## Projecting ray sums

For finite root sets $T,U$ put $W=T\cup U$. Associate to $x\in W$ the
finite set of points of $W$ on its positive rational ray. Two points
have the same associated set precisely when one is a positive rational
multiple of the other. The forward implication uses membership of a
point in its own ray, and the converse uses multiplication and inversion
of positive rational numbers.

For any property invariant under these multiples, `regroup` partitions
the sum over points of $T$ satisfying the property by their associated
sets in $W$. Each fibre is the intersection of $T$ with the corresponding
set. The same partition works for $U$, allowing empty intersections.
Thus `sum_on_rays` transfers equality of the individual ray sums to the
sums over the property.

Take as property that the orthogonal projection lies on the positive
rational ray of a fixed nonzero $\alpha$. Linearity gives invariance.
`project_sum` collects the summands first by their projected roots,
using that these are nonzero, and moves projection through the sum.
This gives `RayDescent.project`, the first assertion of the statement.

## From the selected groups to individual coefficients

For $\alpha\in T'$, let $S$ be the set of roots of $T$ whose projection
belongs to $\mathbb Z\alpha$ (`selection`) and $S'$ the set of nonzero
projections of $S$. On the ray of $\alpha$ the set $S'$ contains
exactly the positive integral multiples of $\alpha$ in $T'$
(`selected_ray`). Indeed, if $n\alpha=q\alpha$ with $n$ integral and
$q$ positive rational, then $n=q$ in $\mathbb R$ since $\alpha\ne0$.
At each such multiple the whole projection fibre lies in $S$, so its
projected coefficient is unchanged (`selected_value`).

The hypothesis supplies, for this $\alpha$, ordinary data $U,\tau,\tau'$
with a ray comparison between $(S,\rho)$ and $(U,\tau)$ at $M$, a ray
comparison between $(S',\rho')$ and the nonzero projections of $U$ with
$\tau'$ at $L$, and the ordinary descent identity
$\tau'=\operatorname{projectedRho}(U,\tau)$ on those projections.
Applying `RayDescent.project` to the comparison at $M$ and using the
ordinary descent identity, `compare` equates the sums of $\rho'$ and of
the projected coefficients of $S$ over the ray of $\alpha$ in $S'$. By
the two facts above these are the sums of $\rho'$ and $r$ over the
positive integral multiples of $\alpha$ in $T'$, formula (10).

Finally suppose some coefficient differs (`invert`). Choose a root of
maximal norm among the exceptions. Every other positive integer multiple
of this root has larger norm and hence equal coefficients. Splitting the
root off from both sums and cancelling all the other terms contradicts
the choice. This proves (9) simultaneously for all of $T'$, which does
not contain zero.
