# Proof by a block diagonal Gram matrix

`starBlockAssembly` proves `StarBlockAssemblyStatement`. The hypothesis
`∑ i, n i = N` gives an equivalence `e` of the block coordinates
`Σ i, Fin (n i)` with `Fin N`; all block diagonals below are reindexed by
`e`. Restrict each
summand to the diagonal copy of the special linear group, form the finite
direct sum by `DirectSumLStatement`, and inflate with trivial Arthur
factor, so the result is tempered. Temperedness of the input identifies
this matrix at every element
with the reindexed block diagonal of the original matrices. Polynomial
entries inflate by renaming the variables. The continuous block diagonal
map on invertible matrices sends the product of the compact closures of
the Weil images to a compact set containing the new Weil image.

Convert parity to Gram matrices by `ParityMatrixStatement`. Their block
diagonal in the same coordinates is invertible. The invariance and twisted
transpose identities follow block by block since simultaneous reindexing
preserves multiplication, transpose and scalar multiplication. Convert
back to bilinear parity. Reindex the diagonal sum for the trace and use
the block triangular determinant formula on the fibers of the block
index for the determinant. The separate sign test covers the empty sum.
