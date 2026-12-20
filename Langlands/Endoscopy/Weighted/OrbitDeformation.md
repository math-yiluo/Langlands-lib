# The signed Levi deformation in polynomial orbit coordinates

`Unramified.OrbitDeformationStatement` is a reduction for a single orbit
chart in characteristic zero. It combines the signed coefficients of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–196 and II.3.2, pp. 281–282 with the polynomial integrals
of II.1.2 (3), pp. 187–189. Compare Arthur, *The local behaviour of weighted
orbital integrals*, Lemmas 5.3 and 5.4, pp. 248–249 and (6.4)–(6.5),
pp. 252–254. The module states the reduction conditional on the orbit and
height data below. It contains neither its proof nor a construction of
those data for a given conjugacy class.

## Orbit and measures

Write $s=a(b)\xi(x)$, with $a$ the split central parameter of `RadicalOrbit`.
`OrbitChart.orbital` integrates the test at $n^{-1}sn$ times a weight
$w(b,x,n)$ using one fixed Haar measure on the rational unipotent radical,
then the measure on $x$, then a finite measure on a compact space of
parameters $y$. It includes the square-root discriminant of $a(b)$ as in
`RadicalOrbit.term`. `IntegrableAt` requires integrability of each of the
three successive integrands, almost everywhere in any remaining variables.

The chart specifies the test at $sv$ in coordinates $q=\theta(x,v)$ as
$1_K(q)\varphi(q)u(b,y,q)$ generically near one, for each $y$ and almost
every $x,v$. The map $\theta$ pushes the product measure to additive Haar
measure. The compact set $K$, bounded measurable density $\varphi$ on $K$
and polynomial vectors belong to a common `LogChart`. Each vector has a
nonzero entry somewhere on $K$ at $b=1$. The multiplier $u$ is locally
constant at each $(1,y,q)$ with $q\in K$. The functions `values` are the
norms of these polynomial vectors at the split parameter coordinates and
$q=\theta(x,s^{-1}n^{-1}sn)$.

## Two assertions

1. `OrbitProductsStatement` takes any ordered tuple of these norms,
   including the empty tuple and tuples with repetitions. Integrating the
   product of their logarithms gives a member of `radicalTerms` of the
   same degree bound. The successive integrability conditions hold near
   one in general position. To see why, reindex the polynomial list by
   the tuple and use ordinary logarithms throughout. The compact logarithmic
   estimate gives integrability on $K$. Near one the multiplier on the
   compact product is given by finitely many locally constant pieces.
   Pulling back by $\theta$ gives integrability in the new variables.
   The radical substitution transfers integrability to the old inner
   variable. Its discriminant factor is nonzero and independent of $x,y$
   in general position near one, so the successive outer integrals retain
   integrability.
2. `OrbitReductionStatement` uses the unmodified weights associated to
   `LeviData.G` and the signed basis coefficients of `LeviWeight`, all
   with the same test and measures. Assume the successive integrability
   conditions for each unmodified weight. On the nonzero test locus,
   `HasCoordinates` requires the intermediate heights to lie under one
   system of heights $H$, with all negative heights positive orthogonal.
   The symmetric modification of $H$ must have the form
   $$z+\sum_\omega \log(\mathrm{values}_\omega)Y_{P,\omega}$$
   in each chamber $P$, with fixed vectors $Y_{P,\omega}$ and a common
   translation $z$ that may depend on the point. This is an almost
   everywhere requirement in the original variables, generically near one.
   The signed sum `deformation` then agrees there as a function of $b$
   with a finite linear combination of `radicalTerms`. Indeed the
   pointwise signed sum gives the modified weight by `SignedLeviStatement`.
   The family condition in `RootHullStatement` permits `LogStatement` to
   expand it with coefficients independent of all integration variables
   and $b$. Integrability on both sides permits moving the two finite
   sums through all three integrals.

With separation of constants, this conclusion supplies the generic equality
needed by `RadicalLimitStatement`. It does not identify a singular orbital
value without specifying its defining limit.
