# Whole columns and fixed Weyl double cosets

AGIKMS §4.3, pp. 86–87, counts the matrices in which each source column occupies a single target row. Here the column and row sizes are the block sizes of two ordered Levi subgroups of \(\mathrm{GL}_n\).

`WholeCell B C` is a minimal Weyl representative \(w\) with
\[
W_B\cap w^{-1}W_Cw=W_B.
\]
By the coordinate criterion `TypeASolomon.intersection_eq_iff`, all coordinates of a source block then have the same destination block. `RowAssignment B C` records this destination for each source block, with the weighted sum of the assigned column sizes equal to each target block size.

`RowAssignment.cells` gives a bijection. A row assignment labels every coordinate of a source block by its destination. Summing over the block index equivalence proves the required fiber cardinalities, and `IsAdmissibleBlockLabeling.existsUnique_minimalRepresentative` realizes these labels. Conversely one reads a label from the first coordinate of each positive source block. The intersection condition makes this choice independent of the coordinate, and counting after permutation proves the row sums.

For coordinate permutations \(u,v\) acting on the respective blocks by \(\sigma,\tau\), `transport_iff` computes the double coset of \(vwu^{-1}\). A permutation with the same destination labels differs on the left by an element of \(W_C\), and multiplication on the right by \(W_B\) preserves labels constant on blocks. Thus `fixedCells` identifies the fixed double cosets among whole cells with assignments satisfying \(f(\sigma i)=\tau(f(i))\). This finite calculation treats arbitrary block permutations and does not assert the vanishing of other geometric pieces.
