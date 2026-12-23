# Torus coordinates for a unitary Levi

For a standard unitary Levi of either parity, `UnitaryBlockTorusStatement` extends arbitrary values on the middle coordinates to a character $t$ of the absolute cocharacter lattice. There are two versions, corresponding to the two products representing transfer for a quadratic extension in the central character comparison of AGIKMS, Appendix A.6, Lemma A.6.1.

Write $j$ for a position in an initial interval and $j^*$ for its reversal. For a pair of invertible complex matrices $A_k,B_k$ on each interval, the character gives indexed triangular diagonals $t(e_j)$ for $A_k$ and $t(-e_{j^*})$ for $B_k$. The product $A_k B_k$ then has `GLBlocks.Coordinates` for the signed block of that interval. The two matrices may be triangularized independently.

For a single invertible complex matrix $A_k$ on each interval, the character instead gives indexed triangular diagonal $t(e_j)^2$ for $A_k$, with $t(e_{j^*})=t(e_j)^{-1}$. The matrix $A_k$ itself has `GLBlocks.Coordinates` for the signed block.

The lattice here is the full diagonal lattice in absolute type A. The statement uses the signed block to pass to the split centre. In the two versions respectively the product of diagonal values on that block is the determinant of $A_kB_k$ or of $A_k$. No simultaneous diagonalization or semisimplicity assumption is needed.
