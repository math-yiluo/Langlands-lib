# Proof of the chart topology assertions

`chartTopology` proves [`ChartTopologyStatement`](ChartTopology.md), the
topological part of the chart in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§1.4 and 4.2. All topologies on group scheme
points are the rational point topologies.

## Closed embedding

The field inclusion $F\to E$ has an $F$-linear left inverse. Both maps
are continuous by the module topology, so this inclusion is a closed
embedding. The affine coefficient change theorem
`BaseChange.Unitary.isClosedEmbedding_affinePointMap` carries this to
$G$-points. The homeomorphisms `rationalPointsAffineHomeomorph` and
`baseChangeCoeffContinuousMulEquiv` identify the resulting coefficient map
with `rationalExtend`.

By `localFieldLinearTopology` the points of $G_E$ form a Hausdorff
topological group. The semidirect product inherits these properties
because $C$ is discrete and acts by continuous automorphisms. Its identity
slice is open, hence closed as a subgroup. Composing scalar extension with
the inclusion of this slice proves the assertion about `chartInclusion`.

## Open subgroup

The extending valuation makes the residue characteristic of $F$ have
valuation strictly below one in $E$. Hence the residue characteristic
of $E$ divides that of $F$, and the two primes are equal. Denote them by
$p$.

For $\mathrm{GL}_n(E)$ with $n>0$, take the first principal congruence
subgroup. Its elements lift to integral invertible matrices reducing to
the identity, so `tendsto_residueChar_powers_of_reduction_eq_one` applies.
For $n=0$ the group is trivial. Pull the open subgroup back along a closed
linear representation of $G_E$, using `localFieldLinearTopology` for its
existence and `MatrixRepresentation.isClosedEmbedding_rationalMatrix` to
reflect convergence of $p^j$-th powers. The inclusion in the identity slice
is an open embedding, so the image is the required open subgroup of the
semidirect product.

## Compactness

Let $L$ be the image of $K$ and suppose $y^m\in L$ with $m>0$. The
union of the compact sets $y^rL$ over $0\leq r<m$ is compact and closed.
Euclidean division of every integer exponent, including negative ones,
puts every integral power of $y$ in that union. Its cyclic closure is
therefore a closed subset of a compact set.
