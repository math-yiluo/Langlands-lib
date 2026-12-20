# Frobenius on the group of periodic points

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 155
uses the vanishing of first cohomology of unramified integral points.
The following construction gives the periodic group used with the
[completed Lang equation](UnramifiedCocycle.md). It is a general algebraic
step in that argument.

Let $F$ be an endomorphism of a group $Q$. The elements fixed by some
positive power of $F$ form `periodicSubgroup F`. The product of two periods
is a period for the product of the points, and inversion preserves any period.

`FrobeniusDegrees` consists of a topological group with specified subgroup
$I$ and Frobenius lift $\phi$ (the group and topology are parameters),
with $\phi^n i$ dense for $n\ge 0$ and $i\in I$. For each positive $m$ it
supplies a locally constant additive degree modulo $m$ taking $\phi^n i$
to $n$ modulo $m$.

`FrobeniusDegrees.apply` evaluates the iterate of $F$ specified by this
degree modulo the minimal period of a point. For any other positive period
$m$, evaluation modulo $m$ gives the same result. Indeed the two locally
constant evaluations agree on the dense set, where both are $F^n$.
`apply_mul` then uses a common period for both factors and their product.
`apply_comp` uses the same period for a point and its iterate, and adds
degrees modulo that period. The identity and inertia act trivially, and
the inverse group element yields an inverse automorphism.

`FrobeniusDegrees.integral` packages this action and the subgroup inclusion
as `IntegralFrobenius`. Its Frobenius lift acts by $F$, and every periodic
point is in the image by construction.
