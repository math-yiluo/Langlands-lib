# Ordinary orbits at one place

`OrdinaryPlace` collects the data that may vary across the places of a
curve. They are the unramified quotient and root datum with Levi, the
local Lie family with its height coordinates, a regular parameter and an
ordinary chart at a chosen toral representative, and a lift of geometric
Frobenius. The chart fixes the torus and its embedding in the ambient group.

The abbreviations `subgroup` and `orbits` use the completed ambient integral
subgroup and `OrdinaryChart.indexedOrbits`. Thus the cells come with their
ordinary indices in the coinvariants of the cocharacter lattice. The
action on the completed torus points is conjugation by the completed field
automorphism of the chosen lift. The test on their image is membership in
the integral subgroup of the base-changed ambient model. Both assertions
follow by unfolding these constructions.

## Comparison with one geometric branch

Over $K((t))$ with $K$ finite, fix a group $G$ on the disc, an identification
$i$ of the chart torus with its generic fibre, and an algebraic closure
$\Omega/K$. `point` is the multiplicative equivalence from the completed
torus points to $G$-loops over $\Omega$ using the expansion chosen by
`CompletedLoops.exists_expansion`. The geometric lift condition supplies
`point_action` directly from that theorem. `point_extend` gives the scheme
map on an extended rational point by applying `branchPoints_extend`.

`ExtendsToModel` asks that the chart's ambient embedding extend along $i$
to a universally closed map of the underlying schemes of the two models.
With this hypothesis, `point_integral` identifies the completed ambient
integral test on the torus with membership in the positive-loop image. It
applies `branchPoints_integral` using the valuation-ring compatibility of
the same chosen expansion. The action and rational point formulas need no
extension hypothesis.
