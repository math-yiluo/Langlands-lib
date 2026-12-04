# Reduction to a reduced geometric curve

`curvePicardTorsion_bound_of_reduced_algClosed` reduces the Picard torsion
bound to proper reduced schemes over algebraically closed fields. For a
proper scheme $X$ over $k$, let $L$ be an algebraic closure, let $X_L$ be
the base change, and let $Z$ be the reduction of $X_L$. Both have
dimension at most one if $X$ does.

Picard pullback to $X_L$ is injective. For a prime $\ell$ invertible in
$k$, the Kummer comparison and étale invariance under reduction identify
its $\ell$-torsion with that of $Z$ as additive groups. The composite
injection on $\ell$-torsion is linear over $\mathbf Z/\ell$. Finiteness
and the rank bound on the torsion of $Z$ therefore give a bound for $X$.
Closed immersion in dimension at most one bounds the arithmetic genus
of $Z$ by that of $X_L$, which equals the arithmetic genus of $X$ by flat
base change. The arithmetic genus of the normalization of $Z$ is exactly
the geometric genus in `curveGeometricGenus`.
[Stacks Project, Tag 0CE6](https://stacks.math.columbia.edu/tag/0CE6)
