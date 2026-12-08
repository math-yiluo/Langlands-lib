# The two factorizations of a three-block Jacquet point

`reindex_threeBlockJacquetPoint` compares the two products of Weyl and
unipotent matrices used to evaluate a section in the three-block open
cell. Reindexing by rank associativity leaves the numeric matrix positions
intact. The reversed Weyl parts send the same three blocks to the same
positions. The unipotent products agree entry by entry after the \(XZ\)
term from matrix multiplication cancels the subtraction in
`threeBlockJacquetChange`.

For positive block ranks over a field, `threeBlockJacquetChange_kernels`
proves that the two products of Jacquet characters also agree. Each
simple-root entry is a corner of one of the two rectangles. The shear
changes the nonadjacent rectangle, while the two corner coordinates
retain their original values.

This is the coordinate computation for the open-cell normalization
of (0.2) in Shahidi, *Fourier transforms of intertwining operators and
Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), §0, p. 72.
