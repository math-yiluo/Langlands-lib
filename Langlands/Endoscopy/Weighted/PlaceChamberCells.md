# Chamber cells over a list of places

`RootInduction.LocalData.LocalFactor.cellsProducts` constructs finite cells
for each rational class of each whole block used in the endoscopic comparison.
The input consists of the local factors at a finite list of auxiliary places,
the normalizations of the retained families and the regular parameter. The
construction uses `LocalChamberCells` and follows the same products as
`IntegralPlaceProducts`.

`LeviBlock.Cells` uses the full root arrangement of the row. At an auxiliary
place, `represents` identifies each block with a local block restricted to
the global chambers. Transport the integral double coset cells through this
identification, with the heights already scaled by the residue degree. This
works for the original group, the induced groups at the top Levi and the
models of all the lower rows.

For a nonempty list the cell indices are iterated pairs in the same order
and with the same parentheses as the product of the blocks. The product
construction in `ChamberCells` applies because admissibility supplies the
required s-finiteness. For the empty list the auxiliary factor is a point of
mass one with one cell. Adjoin the retained place as the first factor. Here
the original family carries its class character, while the induced families
use the constant function one. Splitting on whether the Levi is the top one
selects the corresponding retained family and auxiliary cells. The result
provides sample points and regions for the finite sums in
`HeightBlock.ChamberCells.truncatedFace`.
