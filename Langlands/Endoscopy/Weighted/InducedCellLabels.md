# Compact multiplicities for the induced rows

`LocalFactor.nodeProducts` supplies finite label spaces for the integral
cells of the whole product at every admitted node. The coefficient is one
on every class. The common positive density `nodeFactor` is the retained
half-density times the product of the auxiliary half-densities for that
same induced datum.

For each auxiliary factor, transport the normalized `globalLabels` of
`CompactCellLabels` along its representation identities. Keep the two
kinds of rows separate. At the top use the induced datum and its local
restriction at the place. At a proper Levi use the chosen lower model
and its local restriction. The list induction multiplies the label spaces
and factors as in `PlaceClassLabels`, with the point of mass one for the
empty list. In each case multiply on the left by the labels of the
retained family. Transport along the corresponding equality of rows to
obtain labels on exactly the cell table of `PlaceChamberCells`.

`UnitLabels` uses the trivial character of the integers to express the
constant coefficient. `UnitLabels.withInvariant` retains the label spaces
and density with any given class invariant valued in an abelian group
and the trivial character of that group. This permits the class constraint
in a twisted count to be specified separately from its coefficient.
