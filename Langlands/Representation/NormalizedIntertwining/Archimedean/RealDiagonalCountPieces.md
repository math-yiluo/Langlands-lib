# Exterior counts on the diagonal tensor

This gives a spanning family for the criterion `RealDiagonalCountProjectionStatement`. For every basis index of the finite tensor, `realDiagonalPiece` keeps the block vectors arbitrary and uses the fixed basis vector on the finite side. `realDiagonalBasis` transports the ordinary basis by the translation frame chart. The pieces need only span the tensor, so there is no assertion of individual Lie stability.

`realDiagonalEntries` sums the numbers of entries belonging to a block over all exterior slots. For two distinct blocks exhausting the coordinates, `realDiagonalEntries_add` gives the total `d m` by counting each subset using a filter and its complement. `realDiagonalSupported_of_zero` shows that if the second count is zero then every entry belongs to the first block. Indeed each filtered cardinality is nonnegative, so each vanishes.

`realDiagonalCountPieces` proves `RealDiagonalCountPiecesStatement`. Tensor induction reduces spanning to a pure tensor, where expanding its finite factor in the transported basis yields a sum of vectors from the pieces. Applying the zero-count argument separately to the ordinary and dual indices proves the two support assertions.
