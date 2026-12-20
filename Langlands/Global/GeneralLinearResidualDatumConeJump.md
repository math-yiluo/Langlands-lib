# Removing directly shiftable terms of a singleton jump

For labels $L$ and a pair $(j,h)$, `remainingTerms` retains a coefficient
only if its permutation inverts the pair and fails `AllowsPairShift`.
Otherwise it sets the coefficient to zero. `IsInversionNumerator.remaining`
shows that the same selection on the numerators witnesses the cleared
identities for this family. One keeps the open set and growth constants
of the original family.

Suppose the initial numerators also satisfy `HasConeBounds`.
`IsInversionNumerator.dominantEntry_sub_mem` compares the two dominant
entries on a labelled wall with the specified double offsets at zero and
small tail gaps. In each entry `IsInversionNumerator.dominantEntry_eq_sum`
keeps precisely the sum over permutations inverting the chosen pair.
Subtract these finite sums term by term. For permutations failing the
shift test the difference is zero. For the others the original term has
regular coefficient along the centring segment by
`RegularOnInversionCone.residue`, `AllowsPairShift.centred` and
`AllowsPairShift.crossing`. The replacement coefficient vanishes.
`planeEntry_mem_of_regular` puts each such entry in the span by applying
`HasRegularPlaneSegment.mem` to a family supported on one index. Expanding
`blockSum` identifies its grouped integral with the single plane entry.

`IsPathJump.exists_remaining` applies this comparison at any jump along
an ordered singleton path with the source labels. It uses exactly the same
crossing data to exhibit the replacement jump. The isolated wall, the
identification of its double interval and the stationary tail estimate
supply the geometric hypotheses. The chart labels imply matching ranks
and a common datum class if the chart has only one interval.
`IsDominantNumerator.joinedBlockEntry_eq` introduces the same two scalar
factors in both expressions, so the difference of jumps belongs to the
interval Gram span. This leaves the retained terms together for further
contour calculations.
