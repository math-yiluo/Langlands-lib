# Proof of descent to the rational locus

`endoscopicFixed` proves `EndoscopicFixedStatement`. Via the equivalences
between sections and coefficient points, `mem_range_extend_iff_algebraic`
identifies fixed geometric elements with extensions of rational elements
of the affine target. Injectivity of extension gives uniqueness. The
Galois extension need not have finite degree.

For an equivariant geometric orbit bijection $f$ based at a fixed point,
its value at a rational group element is fixed. If $f(g)$ is fixed, then
$f(σ g)=σ f(g)=f(g)$. Injectivity implies $σ g=g$, so the unique geometric
transporter of a fixed point descends. `fixed_orbit` therefore gives a
bijection between the rational group and the fixed locus.

Apply this argument to both orbit maps of the geometric bitorsor. The
compatibilities in `IsInduced` supply equivariance. Restriction preserves
the action laws and commutation. The resulting bitorsor uses the given
nonemptiness hypothesis. Equality of adjoints follows by applying the
injective geometric left orbit map and rewriting both sides as the same
right action. The conjugation comparison follows by expanding the two
actions and extending the inverse. Conversely, any such bitorsor has a
nonempty underlying set by definition.
