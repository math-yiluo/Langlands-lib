# Counting roots across a Cayley wall

For a compact Cartan with distinguished root $\beta$ and remaining positive roots $S$, `wallRelativeQ` counts one for $\beta$ and one for each moving pair represented in `wallPairedRoots S β`. The count applies when $S$ omits both signs of $\beta$ and adjoining either sign gives a positive system in an inner type group.

`card_wall_partition` applies `wall_product_pair` from `CompactResidualPairing` to the constant function $2$. Injectivity of real powers of $2$ on natural exponents recovers the cardinality of $S$ as the number of orthogonal roots plus twice the number of moving pairs.

For the inverse Cayley Cartan of a real root triple, assume that Cartan is compact, the compact coroot generator equals the inverse Cayley normal, and the parabolic split part equals the split subspace of the original Cartan. Then `finrank_wall_zeroLevi` proves

$$\dim_{\mathbb R}\mathfrak g+1=\dim_{\mathbb R}\mathfrak m+4\,\mathrm{wallRelativeQ}(S,\beta)$$

for the Lie algebra of the norm-one Levi $M$. The compact wall chart and `wallLeviCartanEquiv` give a Cartan dimension difference of one. The dimension formula in `CompactCartanWeight` adds twice the number of positive roots to each Cartan dimension. `CayleyLeviPositive` identifies the positive roots of the Levi bijectively with the orthogonal roots in $S$, so subtracting their contribution gives the displayed equality.
