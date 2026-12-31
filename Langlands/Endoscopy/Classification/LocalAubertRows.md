# The terminal sign on the two GL rows of a swap

The GL step of AGIKMS §5.4 uses the tempered case of the twisted Aubert comparison of §4.3. For a swap of the two special linear factors, `GLTransport.forSwap` views the transport from the original key to the given key as a `GLComparison`. The cut complex, support, operators and coordinates are unchanged. In particular the two detector predicates agree by definition.

`Swap.comparison_of_rows` assumes `ColumnWeylStatement` and uses a family of positive dimensional tempered Arthur parameters of common parity. The total degree must match the target. The source and swapped Arthur rows must be realized as the two GL rows on the given table, including the extensions of their operators. Under these hypotheses it produces a GL comparison detecting `MixedCross.sign` of the family. Its map from target coordinates to source coordinates agrees with the change of charts of the two rows.

The proof obtains the terminal sign from the column comparison. `MixedFactorSign.detects` chooses the supporting shape and reads the terminal intertwiner in the target row. Reinterpreting this transport on the swap preserves the detector and gives the chart equality by `transport_changeGL`. Identifying the sign with the packet sign requires comparing infinitesimal classes. Haar and matching compatibility are separate conditions on the chart change.
