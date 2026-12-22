# Chamber order on a coroot family

`CorootFamily.InChamberOrder` is the lexicographic sign condition for a full
family on the split part of a parabolic pair $P$. For a positive restricted
root, each coroot value must be nonnegative if all earlier values vanish.
In particular `head_closed` gives the closed chamber test for the first step
of `hasCayleyDescent_of_coroot`.

`componentSplitProjection` takes $H$ in the split part of $P$ to $H$ minus
its projection on the split part of $Q$, where the latter is contained in the
former. This is the split projection to the component pair of
`Q.zeroLeviParabolic P hle`. Its formula sends the regular element of $P$ to
the regular element of the component pair. The proof of
`positiveRoot_comp_componentSplitProjection` pulls back a positive root along
this map. A nonzero root vector still has the required bracket because it lies
in the Lie algebra of the zero Levi and commutes with the subtracted term.
Positivity on the regular element also guarantees that the pullback is nonzero.

For $Q$ with split part the first coroot line, this projection kills the first
coroot and sends each successor to the corresponding coroot of `CorootFamily.tail`.
Hence if a positive root of the component pair vanishes on the predecessors of
one entry, its pullback vanishes on all predecessors of the corresponding entry
upstairs. This proves `tail_inChamberOrder` by the original sign condition.
