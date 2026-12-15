# Exact sequences and covered regular-cell multiplicities

`kpCoveredCellCount` counts a tuple in `kpCoveredCellExponents`, the multiset of normalized lattice characters on the fixed Jacquet space. The lattice uses the central power lift in odd degree. This construction uses the hypotheses of `KPCellLattice`, in particular a splitting over the subgroup with diagonal reduction, degree prime to the residue characteristic, and a contracting element of the field.

## Additivity

In `kpCoveredCellExponents_add` the kernel acts by the specified character on the middle representation of an admissible short exact sequence. Injectivity and surjectivity of the intertwining maps give the same action on both ends. Apply `Character.distribution_eq_add_of_isShortExact` to the projected regular test for each strict weight. By `kpProjectedRegularCell_expansion`, the common factor is the order of the kernel times the Haar mass of the lifted subgroup. The subgroup is compact and open, so this factor is nonzero. Cancelling it gives equality of sums of tuple characters, and `kpCellCharacterSum_injective` recovers the multiset identity. Counting a given tuple yields `kpCoveredCellCount_add` for a subrepresentation and its quotient.

## Fixed-space bound

Evaluating `trace_eq_kpLatticeExponents` at the identity gives `card_kpLatticeExponents`. Each character contributes one and the identity has trace equal to the dimension. For the covered lattice this dimension is at most the dimension of the original fixed space at the lifted level. Indeed, `kpCoveredRegularCell_contraction` at a strictly decreasing integral weight gives a surjective fixed Jacquet map. This proves `card_kpCoveredCellExponents_le`, hence `kpCoveredCellCount_vanish_of_level_zero`. This bound needs no kernel character hypothesis.
