# Recovering singular rows by interpolation

`Langlands.Stabilization.Ordinary.Local.singularTransfer` proves
[`SingularTransferStatement`](SingularTransfer.md). It uses the
[interpolation and recovery theorem](ShalikaCoordinatesProof.md) and
[transfer of vanishing](../../../Endoscopy/Weighted/OrbitalGermProof.md).

Choose source test classes $x_j$ with $b_i(x_j)=\mathbf 1_{i=j}$, using
the linear interpolating section of the first half of
`ShalikaCoordinatesStatement`. Put $C(k,j)=d_k(Tx_j)$. The source
expansion `shalika_expansion` gives $A_i(x_j)=g_j(i)$ near the source
support, simultaneously for all $j$ by finiteness. By `dualMap_eval` the
transpose of $T$ sends $B_y$ to $\sum_i m(y,i)A_i$ for regular $y$, and
`RowsNear` places the support of each row eventually in that source
neighbourhood. Together they give

$$
 B_y(Tx_j)=\sum_i m(y,i)g_j(i)
$$

on the matching locus near the target support. Apply recovery (the second
half of `ShalikaCoordinatesStatement`, with the detecting set
`m.regular`) on the target to each $Tx_j$. Any matrix satisfying the
regular equations must equal $C$. Conversely, `shalika_expansion` for the
stable basis $d$ on the target, applied to these same tests, proves the
equations for $C$.

To identify the matrix with transpose transfer, use
`RowsNear.transfer_vanishing`. Each $T^\vee d_k$ kills the source
vanishing subspace, hence has an expansion in the basis $b$ by
`Module.Basis.sum_repr`. Evaluate any such expansion at $x_j$ to see
that its coefficient at $j$ equals $C(k,j)$. This proves both directions
of the characterization and the asserted uniqueness.
