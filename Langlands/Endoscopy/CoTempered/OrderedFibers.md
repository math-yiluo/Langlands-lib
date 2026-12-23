# Connected fibers for the ordered packet comparison

`OrderedFibersStatement` derives the fiber condition in `OrderedSwap` from
properties of one full packet. Assume the pairing takes sign values and
bijectively labels the occurrences by full characters, the packet has no
multiplicities, and the determinant action is realized on both models and
occurrences as in `PacketTable.EvenAction`. For a positive even orthogonal
row with a chosen reflection, there is an injectively labeled connected
table. Its fibers consist exactly of an occurrence and its determinant
twist, allowing the twist to fix that occurrence. The twisting character is
the one attached to the chosen reflection.

For a local system satisfying `TemperedInput` and `StarTablePairings`,
at any tempered key within the degree bound the determinant action on the
original table supplies both the action and the fiber condition on the
bounded table. The bound includes equality. Only the fiber conclusion
requires the `Outer` condition.

This is a consequence of restriction of characters to the image of the
kernel of the determinant in the full component group. It relates the
tempered inputs to `StarSegmentGeometry` and `OrderedSwap.ChartData` in
the application of the scalar equation. It does not establish the
determinant action or the parametrization by full characters.
