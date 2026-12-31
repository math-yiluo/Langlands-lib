# Ordered transfer from a measured atlas

`Orbital.Atlas.groupChart` uses the ordered entry of an atlas at the
embedding selected by `D.choice x s`. The resulting chart belongs to
`U.table.row.OrderedCuts x s`. In particular it can be used after
`GLComparison.Coordinates.install`, which leaves the ordered entries intact.

Write \(G,H,J\) for the ambient, positive and negative group labels and
\(d\) for `PacketTable.correction`. The definition of `Transfers.row` uses
the tensor multiplied by
\[
   r = \frac{d(G)}{d(H)d(J)}.
\]
The ordered factor in `rowDatum` is therefore multiplied by \(r^{-1}\).
This accounts for the difference between the two index conventions even
when a split even orthogonal group has degree zero.

`Datum.adjust` retains the measures, representatives, factor terms and
relative factor. It multiplies the scalar and the absolute factor by the
same unit \(c\). `adjust_iff` uses `MatchingData.matches_scaled` from
`AubertRowScale` and independence of representatives to move \(c^{-1}\)
onto the target test. `Ordered.matches_scaled` identifies the witness in
the definition of `Ordered.Matches` by its pointwise values, then applies
the equivalences in `PacketMatchingProof` to obtain the raw matching
equation with adjusted factor.

`Atlas.row_embedding` applies that identity with \(c=r^{-1}\). It uses the
full source test on the coset specified by the chart and the tensor of
the two connected restrictions in the given order. The proof works for
all full source tests. `Atlas.groupChart` specializes it to supported
tests. The construction requires the central and torus measures, the
class correspondences and the two identifications of quotient integrands
and their measures in `OrderedOrbital`. It provides the matching
equivalence from the atlas lookup without requiring a separate matching
assumption.
