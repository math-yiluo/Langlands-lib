# Fixed whole-column cells at a stable cut

In the fixed double coset calculation of AGIKMS §4.3, pp. 86–87, a pair of columns can contribute to either orientation of a pair of rows. The complex indexes its terms by sets of cuts. `RowOrbits.FitsCut` relates these descriptions. For \(m\) paired rows on each side, the cut set must have \(m\) elements weakly to the left of their reflections. Their increasing enumeration, converted from zero-based indices to boundary positions, must give the successive partial sums of the row sizes on the `true` side.

`ColumnOrbits.balanced_iff_cuts` assumes this relation and stability of the cut set. The width at each row is the sum of the placed weights through that row, by interchanging the sums over rows and columns. Every row pair is used, so these widths strictly increase. Their total bound puts the corresponding cuts on the left. The increasing enumeration of the left cuts is therefore unique, and adding the reflections recovers the entire stable set, counting a middle cut only once.

Equality of the row weights gives the prescribed cuts by the partial sum formula. Conversely, equality of cuts identifies the two increasing enumerations. Partial sums determine the weights by induction, cancelling the earlier summands at each step.

`ColumnOrbits.atCut` uses the number of left cuts to recover the placement's row count in `PairSizes.AtCut`. Composing with the fixed cell equivalence of `RowOrbits` gives `ColumnOrbits.fixedAtCut` for permutations inducing the specified actions on blocks.
