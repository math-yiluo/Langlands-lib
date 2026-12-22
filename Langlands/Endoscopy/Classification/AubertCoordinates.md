# Principal matching in the GL coordinates of the cut complex

`PacketTable.GLComparison.Coordinates` relates a rational twisted group to the
matrix group of the GL cut complex. The rational chart intertwines the
rational automorphism with the matrix involution. Both packet realizations
assign the same volume as the rational Haar measure to the image of a single
compact set with nonempty interior.

This is an internal specialization of the transport in `AubertPacketRows`.
`OrbitChart.ofVolume` sends the compact set through an open homeomorphism.
Injectivity identifies its inverse image with the original set, so Haar
uniqueness in `Calibrated.map_eq` gives equality of the pushed measures. The
charts `Coordinates.target` and `Coordinates.source` compose the rational
chart with the two GL identifications. The twist equations follow by
composition. In `Coordinates.change` the inverse of the target identification
cancels that identification.

On the classical side `GLComparison.sourceConnected` transports the chart of
the identity component along the equality of catalog groups, using
`connectedMap_haar`. This keeps the restricted measure on the identity
component, including for the full even orthogonal group.

`Coordinates.principalKeys` derives second countability from the rational
charts and applies `principalKeys_of_matchingData`. For a matching pair at
the swapped key it produces a matching GL test at the original key whose
extended trace equals the input trace. It assumes that both packet predicates
are given by the same rational matching data in the displayed coordinates.
The existence of the rational model and its volume normalization remain
explicit inputs.
