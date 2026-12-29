# The ordinary Lie origin with a full ambient matching

This is the version of `PinnedOrdinaryOrigin` for `ExponentialPosition.FullTransfer`. The new origin consists of a transporter `u` from the initial pinned point, a system of class representatives based at its image, and a torus class map with the Tate evaluation property. The construction uses only the target in the full matching and the representatives proved in `PinnedFullTransfer`.

`OrdinaryOrigin.classes` identifies the original refined index with the rational classes at the new origin. By `PinnedLieTarget.rationalFactor_eq_weight`, the pinned coefficient factors as its value at `u` times the ordinary weight evaluated with the inverse dual parameter. `coefficient` multiplies this by the group multiplier. `comparison` applies that identity to the group term with the same inverse translate as the integral.

`normalized_iff` uses the lift calculation of `PinnedFullScalar` to test when the two constant factors have product one. The equality required is that the source lift at the base times the Lie value at `u` equals the target lift at the row point. `factor` and `normalized` apply this test to the combined coefficient and the original weighted term respectively. The comparison allows either of the two constant factors to be nontrivial.
