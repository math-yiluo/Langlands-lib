# Opposite root coordinates in the depth-zero grade

Let a normalized chart realize the transport at a position $z$, under Waldspurger's prime condition for a bound on the rank. Theorem `exists_opposite_map` constructs a map from the depth-zero grade to itself with zero toral component. It exchanges the supports of opposite roots and is injective on the root components. In particular `Transport.Occurs.opposite` and `Transport.Occurs.exists_opposite` give the occurrence of the opposite of any root occurring in depth zero.

This is a consequence of the coordinate description of `Transport.grade` in `FacetReduction` and the bracket comparison in `FacetSplitChartRelations`. It is useful when counting the two sides of a wall in the Iwahori index formula. For each root $a$, take the integral scalar $n_a$ in the bracket between its root vector and the opposite root vector. A split model normalized by the same words supplies these scalars, nonzero in the residue field. The new coordinate at $a$ is

$$
(n_a x_{-a})^{-1},
$$

with inverse of zero equal to zero. The formula recovers every old root coordinate. Opposite depths have the same denominator, so the condition of vanishing outside the tame value group is preserved. At tame depths the two multipliers of a tame operator have product one by `TransportGeneration.multiplier_add`. Moreover `Chart.Realizes.residue_opposite` identifies $n_a$ with the product of the two root residues times $n_{\tau a}$. Together these identities give the required descent equation after reciprocation. No linearity of this map is asserted.
