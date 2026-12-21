# Common rational matching data at the two packet keys

Use the same rational transfer datum in two pairs of charts. On the key
where Levi descent is used, close the rows under changes of representatives.

`Rational.MatchingData` groups the factor, measure compatibility, convergence,
character and representative data for the ordinary auxiliary chart in
`AubertMatching`. Its `Matches` is the normalized `SimultaneousTransfer`
matching formula. For characteristic zero the fixed family `fixed` presents
that formula by `matches_rows` and has separated rational transversals by
`separated`. The compatibility field records the geometric measure condition.
The finite sum comparisons apply to the chosen measures directly.

In the pair of charts at a key, `UsesMatchingData` means that the packet
matching predicate is that formula on the pulled back tests. The classical
test is first restricted to the identity component. `presents_fixed` follows
by applying `Transfers.presents_chartRows` of `AubertRow`. Closure under
representative changes preserves this presentation by
`PresentsRows.saturation`, giving `presents_rationalRows`. To prove
`replete_rationalRows`, pull a conjugacy back through each chart. The
conjugating element lifts by surjectivity, and injectivity then gives a
conjugacy in the original list. This proves separation of the transported
lists, so `replete_saturation` applies.

Suppose both pairs of charts commute with the coordinate changes of
`SwapPrincipal`. Each fixed equation at the original key comes from a fixed
equation at the swapped key by `covers_chartRows`. The latter equation is
still present in the enlarged family at the swapped key, proving
`covers_rationalRows`. The GL coordinate change is calibrated by composition
of Haar pushforwards. Hence `principalKeys_of_matchingData` gives a matching
test at the original key with the required equality of twisted traces by
`principalKeys_of_rows`. It assumes the two identifications with the same
rational matching datum and the two commuting chart identities. The
construction of a geometric datum from a packet parameter is separate.
