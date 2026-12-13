# Transporters near a point of a split torus

`exists_splitTransporterNeighborhood` is a local separation lemma for the
variation of regular centralizers. It uses a faithful representation diagonal
on rational points of a split torus, as provided by
`StronglyRegularTorusPoint.exists_rationalDiagonal`.

Each diagonal entry varies continuously. Finitely many simultaneous inequalities
ensure that entries from different eigenspaces of the original point remain
unequal even when evaluated at two different nearby torus points. On any
coefficient algebra the difference of these entries is a unit. The matrix
intertwining equation therefore makes every entry between distinct original
eigenspaces zero. The transporter commutes with the original diagonal matrix,
and faithfulness gives the corresponding group identity.
