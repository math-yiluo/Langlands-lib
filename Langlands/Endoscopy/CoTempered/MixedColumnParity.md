# Parity and the involution on the infinitesimal classes

`RowContext.weilDual` acts on the same irreducible Weil classes as the pair count in `MixedCross.sign`. This implements the choice of ordinary or conjugate duality for the statistic in AGIKMS Proposition 4.1.3. The following arguments derive a reduction for the actual operators.

For the untwisted case the invariant form for a summand restricts to the infinitesimal diagonal. Evaluation in the second variable gives an equivalence from the diagonal Weil representation to its dual. The resulting equality in the exact Grothendieck group fixes its coefficient vector under duality. Evaluating at each dual basis vector proves equality of multiplicities. In the quadratic case `QuadraticWeilLift.infinitesimalClasses_stable` gives the analogous result. Both actions are involutions.

`WeilColumns` records an injective map from Weil classes to cuspidal classes, its compatibility with pullback by the pinned twist and the equality between the image of the infinitesimal multiset and the cuspidal content of the Artin label. Given this comparison, `WeilColumns.paired` sums the multisets over the whole family before forming orbits. This allows a pair to have members from different summands.

`WeilColumns.tempered` assumes the supercuspidal correspondence and its assembly into the full correspondence of the row, together with `ColumnWeylStatement`. It uses the ordinary heads for the two rows and the centeredness and swap calculation for tempered labels. The exponent in `PairedColumns.terminal` then agrees by definition with the one in `MixedCross.sign`. The result is `TemperedComparison` for this row context.
