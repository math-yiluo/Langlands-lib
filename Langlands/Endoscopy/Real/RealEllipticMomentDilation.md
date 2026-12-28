# Orienting and dilating the moment isometry

For strictly decreasing positive frequencies $k$, `EllipticCorner.exists_special_moment` gives the conclusion of `exists_moment_isometry` with determinant one. The determinant of an isometry squares to one by `det_sq` in `RealEllipticFrameProof`. If the determinant is negative one, interchange the two columns on the zero plane using `EllipticKernel.flip`. This preserves the signed columns by the involution property of `realIndex` and the square of the plane sign. It preserves the pairing because the interchange commutes with swapping opposite axes. Reindexing the sum in `frequencyForm` leaves it unchanged since both affected frequencies are zero. The interchange reverses the determinant.

## Real dilation

`stretch m t` is the diagonal matrix with entries $t^{r_i}$ for the signed grades $r_i$. The grade is invariant under `realIndex`, hence left multiplication by this matrix preserves signed columns for real $t$. For $t\ne 0$ opposite axes have reciprocal entries, so the determinant is one and left multiplication preserves isometries.

If $T(Q)$ denotes `frequencyForm k Q` and $A(t)$ denotes the dilation, `stretch_form` gives
$$
t\, T(A(t)Q)_{ij}=t^{r_i-r_j+1} T(Q)_{ij}.
$$
This follows by paired transposition of the left factor and diagonal multiplication. It uses the grading that occurs in `EllipticCone.cochar`, here directly on the vector representation.

Assume $T(Q)$ agrees with `matrix (nilpotent m)` on negative grades. Then `stretch_limit` gives convergence of these rescaled matrices to the lowering matrix along every sequence of nonzero real parameters tending to zero. The proof is entrywise. Below grade $-1$ the entries already vanish. In grade $-1$ the exponent is zero. In the remaining grades the exponent is a positive integer, and the lowering matrix has zero entry.
