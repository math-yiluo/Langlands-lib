# From rational matching to packet and Levi matching

`PacketTable.Transfers.orderedMatching` proves
[`OrderedMatchingStatement`](OrderedMatching.md) assuming the
[ordered orbital comparison](OrderedOrbital.md) and the
[raw and normalized matching comparison](../Transfer/Matching.md).

## The packet relation

For a supported test `f` and a pair `t`, `GroupChart.embedding` identifies
matching for the chosen embedding with raw matching of the rational tests
`C.source f` and `C.target t`. Apply `OrderedOrbitalStatement` to
`C.onSource f hf` and `C.onTarget t`. With `Transfer.MatchingStatement`,
this gives an equivalence between ordered matching of `f` with `pair t`
and raw matching of the same rational tests. Composing the first
equivalence with the reverse of the second proves `Realizes`.

## Existence at each Levi

Fix a cut, a Weyl class above it and a supported Levi test `h`. The source
clause of `LeviCharts` supplies a rational test `u` representing `h`.
For this occurrence `m`, the local solutions glue by
[`LocalMatching.LocalSolutions.existsMatches`](../SimultaneousTransfer/SingleTransfer.md)
to give `m.rows.ExistsMatches`.

By the definitions of [`LocalMatching.rows`](../SimultaneousTransfer/LocalCoordinates.md)
and [`Factors.rows`](../SimultaneousTransfer/TransitionRows.md), these are
the normalized rows for `X.d`, `V.s` and the representatives
`fun δ => NormData.consistent (m.reps δ)`. Specialize
`Transfer.MatchingStatement` with `m.measures` and those same data.
Its existence equivalence gives a raw match `v` for `u`.

The target clause of `LeviCharts` represents `v` by a test `k` on the
ordered product of the two Levis. The implication from raw to ordered
matching in `OrderedOrbitalStatement` now gives the row equalities for
`h` and `k`. This proves `LeviMatches` without requiring `k` to be a
pure tensor.
