# Inserting matrix groups on a subset of coordinates

Choose an injection between two finite coordinate sets. The image and
its complement give a block decomposition of the larger matrix space.
`coordinateMatrixEmbedding` inserts the matrix on the image and the
identity on the complement, with zero off-diagonal blocks. Its
multiplicativity follows from block multiplication and its determinant
is the original determinant. It gives maps on matrix units and on
special linear matrices, and restriction to the image coordinates
proves injectivity.

The insertion sends a transvection to the transvection on its two image
coordinates, as can be seen from the formula as the identity plus a
single entry. This allows the det-one embeddings used in block
restriction to include the determinant coordinate even if a gap
separates it from the other coordinates.

This is the matrix insertion needed for Banks, Levy and Sepanski,
*Block-compatible metaplectic cocycles*, §3, Corollary 9, printed
pp. 154–155 (PDF pp. 24–25), after the determinant embedding of §3,
printed p. 146 (PDF p. 16).
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
