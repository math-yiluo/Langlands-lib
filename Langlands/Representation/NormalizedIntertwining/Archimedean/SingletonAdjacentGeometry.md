# Adjacent transpositions of singleton blocks

This module specializes the Weyl representative and inversion
coordinates of the standard intertwining integral in
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`.
An adjacent transposition of singleton blocks reverses just the
order of the adjacent pair. Each block has dimension one, so the
inversion coordinates form a singleton.

The proof identifies the coordinate permutation with the same adjacent
transposition. The Tits exponents vanish except at the first member of
the pair, where the exponent is one. The inversion radical is the
upper transvection of that pair, as seen from its entries. Consequently
the product of the inverse Weyl representative and the inversion
radical has the two-by-two part \(\left(\begin{smallmatrix}0&-1\\1&z
\end{smallmatrix}\right)\), with \(z\) the unique scalar coordinate.
Evaluation at this coordinate preserves the product measure. Comparing
matrix entries also splits the signed chart into an upper transvection,
two reciprocal diagonal entries, and a matrix with prescribed compact
rows. This factorization applies to both the real rotation and the
complex unitary chart.
