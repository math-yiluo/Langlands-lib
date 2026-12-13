# Simultaneous replacement in the Eisenstein section space

`KPComplexEisensteinReplacement S j k s` requires that for every $f\in S$ and
tuple $y$ of complex matrices, the function
$$
 g\longmapsto f(B(g)J(y))\prod_v F_v(q(g)_v)
$$
belongs to $S$ whenever $F_v$ is a compact-finite principal series vector of
parameters $(k_v,s_v)$. Here $q$, $J$ and $B$ are the complex coordinates,
split lift and finite part of `KPComplexSphericalExpansion`.

`kpComplexEisensteinReplacement` proves this stability for compact-finite
Eisenstein sections over a totally imaginary field, assuming the Eisenstein
character law, continuous complex splittings and membership of the one-place
left slices in the indicated principal series. The local projections must be
local homeomorphisms, with open lifted levels almost everywhere, coefficients
killed by the covering degree and the prescribed rational lift.

The main point is preservation of left transformation laws. For $m$ projecting
to an upper triangular matrix, each complex coordinate factors as a diagonal
times an upper unipotent. By principal series covariance, the action of that
coordinate has the same weight on the slice of $f$ and on the corresponding
$F_v$. Inserting the places successively gives a common product weight $c$.
If $f(mg)=z f(g)$, commutation of $J(q(m))$ with $B(m)$ gives
$$
 c f(B(m)B(g)J(y))=f(m B(g)J(y))=z f(B(g)J(y)).
$$
The product of the $F_v$ at $q(mg)$ equals $c$ times that at $q(g)$, so the
replacement satisfies the same law. Apply this to the inducing subgroup,
block unipotent lifts and rational diagonal lifts. The remaining regularity
and compact finiteness follow from `KPComplexReplacementRegularity` and
genuineness of Eisenstein sections.

For positive rank `kpComplexSphericalExpansion_of_principalSeries` now gives
`KPComplexSphericalExpansion`. Use `kpComplexSphericalInterpolation` to write the
section as a finite sum. Stability and preservation of finite right periods
apply to each summand and to every new tuple of compact-finite flat families
evaluated at the same parameters. Their finite factor $b\mapsto f(bJ(y))$
depends only on the interpolation point and the original section.
