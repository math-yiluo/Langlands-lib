# Marked entries from a singleton shift

This is the local contribution of a single labelled chart to the contour argument of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, pp. 660–663. It uses the actual jump integrals of `singleton_shift_of_tubes` before changing the bases of the joined terms.

`crossingBlockEntry` pairs the translated block sum with the transverse residue coefficients on the Euclidean hyperplane orthogonal to the centre difference normal. It includes the contour factor $2\pi$ and the factor $\sqrt{m_j m_h/(m_j+m_h)}$ converting the measure. `crossingBlockEntry_eq` identifies this integral with `joinedBlockEntry` for every `IsCrossingChart`, by the measure-preserving isometry in that condition.

`markedBlockEntry` uses `joinTargetsEquiv` to assign each jump to the mark obtained by lengthening the corresponding interval in the tail after the singleton. It gives every insertion of that singleton the stationary grouped value. The definition uses `intervalMoveEntries`, whose default values outside these outputs have no role in the shift.

`isIntervalMove_markedBlockEntry` assumes the labelled singleton segment, a smooth compactly supported test function and `HasRealTubeBounds` at each real plane along the segment. Apply `singleton_shift_of_tubes`, use `crossingBlockEntry_eq` on each of its shorter charts and reindex the finite sum by the equivalence of targets with positions. This proves the move equality without an additional hypothesis identifying its marked terms.

`markedBlockEntry_insertionChart` realizes the stationary mark on the reindexed chart by `markTail_insertion` and `groupedEntry_reindex`. The permutation fixes the prefix, preserving admissibility, and preserves separation. `markedBlockEntry_joinChart` uses `HasDatumLabels.exists_joinBase` and `IsJoinBase.markTail_eq` to realize the lengthened mark. It gives an admissible separated base on the shorter chart and evaluates the jump half a unit above it in the lengthened direction. The analytic tube estimates and the subsequent change of base and regrouping of the jumps are outside this result.
