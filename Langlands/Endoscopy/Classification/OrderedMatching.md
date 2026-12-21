# Packet matching and Levi transfer in rational coordinates

`PacketTable.Transfers.OrderedMatchingStatement` applies
[OrderedOrbital](OrderedOrbital.md) to two distinct inputs of the ordered
Jacquet comparison. It assumes the orbital comparison and the
[single-datum comparison](../Transfer/Matching.md) of raw and normalized
equations over a nonarchimedean local field of characteristic zero.
The distinction between the ambient datum and its Levi occurrences is
the one used by Xu, Appendix A, pp. 946–947, in (A.1)–(A.2).

## Packet datum

Fix the table, the transfer choices, the key and the representative.
`OrderedCuts.GroupChart` records a single rational `LocalMatching` in the
following way. One map takes ambient tests to source tests. A separate
map takes ordered pairs of connected tests to auxiliary tests. On the
prescribed component the first map must compare the source integrands,
and on every ordered pair the second must compare the target integrands
for the tensor transported to the two side keys. Both comparisons use
the same class lists and row scales.

The `embedding` field requires that the table's `ECR` relation for its
chosen embedding be the raw rational matching relation in these
coordinates on supported tests. In particular, matching for an unrelated
choice of twisting characters or normalization would not suffice.
The first conclusion is `OrderedCuts.Realizes`, which identifies the
packet relation with equality of the ordered conjugacy rows.

## Levi occurrences

`OrderedCuts.LeviCharts` uses a separate rational occurrence for every
ambient cut and every Weyl class above it. For each supported Levi test
one needs a source test with the specified comparison of integrands.
In the opposite direction every auxiliary test must have a corresponding
test on the product of the two Levis. This product test need not be a
single tensor.

Each occurrence must admit `LocalMatching.LocalSolutions`, including
the zero-dimensional parameter space and the local solutions of the
normalized equations from [SingleTransfer](../SimultaneousTransfer/SingleTransfer.md).
The conclusion `OrderedCuts.LeviMatches` is existence of an ordered
match for every supported Levi test at every such occurrence. The
single-datum statement permits passage from the normalized equations
to the raw equations with all transversals. Compatibility among different
Levi occurrences and existence of the coordinate data remain separate
geometric questions.
