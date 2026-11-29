# Coordinate insertion with the determinant entry

`determinantCoordinateEmbedding` extends a coordinate injection by
sending the additional coordinate to the last coordinate of the
ambient special linear group. If the two indices are in the inserted
block, the matrix retains its entries. If either index is outside the
block, the corresponding matrix entry is the identity entry.
The `determinantEmbedding_cross` formula gives zero for entries between
the original block and the appended determinant coordinate.

`determinantEmbedding_glCoordinateEmbedding` proves equality of the
two composites from the small general linear group to the large
special linear group. One composite inserts the matrix and then
appends the inverse determinant. The other appends the inverse
determinant and then inserts the resulting determinant-one matrix on
the extended coordinates. Determinant preservation and the matrix
entry formulas prove the equality.

This is the comparison between the determinant embedding and the block
insertion in Banks, Levy and Sepanski, *Block-compatible metaplectic
cocycles*, §3, printed p. 146 (PDF p. 16), and Corollary 9, printed
pp. 154–155 (PDF pp. 24–25).
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
