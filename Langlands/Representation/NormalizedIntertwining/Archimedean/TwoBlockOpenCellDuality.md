# Inverse transpose on the two-block open cell

`TwoBlockOpenCellDualityFor` gives the determinant and open-cell formulas for inverse transpose after relabelling the two blocks. Relabelling exchanges the two diagonal blocks. Inverse transpose inverts the two diagonal determinants and returns a matrix in the upper parabolic.

The open-cell identity in `ArchimedeanTwoBlockOpenCell` expresses the Weyl representative times the integration radical as a lower unipotent times the Weyl representative. On the lower unipotent, the inverse gives the negative coordinate, and transposing and exchanging the indices place its transpose in the new lower block. The right argument absorbs the two constant Weyl factors.

These are block-coordinate identities for applying the rectangular determinant reduction of Olshanskii, *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5, with the two blocks exchanged.
