# The full adelic cover of a KP block

For KP data with the same degree and parameter in positive ambient rank and in the ranks of a block decomposition, `fullBlockEquiv` identifies each lower-rank adelic cover with the inverse image of the corresponding single linear block in the ambient covered Levi. The equivalence is over the linear block group and respects the central coefficients and the rational splittings. Its restriction to idelic determinant powers is `idelePowerBlockEquiv`. `fullBlockHomeomorph` equips this equivalence with continuity in both directions.

The construction restricts the codomain of `rationalAdelicBlock` to the covered block using its projection formula. An element of the kernel has trivial projection in the lower rank and hence is a coefficient. The identity on coefficients gives injectivity. For surjectivity, first lift the projected matrix to a lower-rank covering element. Its image differs from the desired element by a central coefficient, which lifts as well.

Continuity is inherited from the map to the ambient cover. By `KPLeviBlockHomeomorph` the projection from the covered block is continuous and locally injective. Its composite with the equivalence is the open projection of the lower-rank KP cover. Hence `isOpenMap_of_locallyInjective_comp` gives openness, proving inverse continuity.
