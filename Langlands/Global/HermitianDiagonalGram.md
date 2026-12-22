# Compact bounds for Gram entries of adelic diagonal forms

For a finite dimensional rational algebra $D$ with involution and a diagonal
form on $D^I$, `adelicDiagonalPair` evaluates the full algebra-valued form
after real and finite adelic scalar extension. The two bilinear maps are
continuous in the module topologies by `diagonalBilinear` and finite
generation. On a pair of rational vectors subjected to a common adelic
isometry, `diagonalPair_tmul` identifies the result with the diagonal image
of the rational pairing.

`exists_finite_diagonalGram` applies `finite_rational_levels` to the two
projections of the compact pairing image of $C\times C$. This gives a finite
set of rational entries for all pairs whose transformed vectors belong to
$C$, independent of the isometry.

`exists_diagonal_packing` uses this bound on the differences of a compact
neighborhood of zero. The real images of the nonzero entries in that finite
set form a closed set missing zero. By continuity one can shrink to a compact
neighborhood $W$ for which the real self-pairing of every difference avoids
that set. A difference in an isometric image of the rational lattice must
then come from a rational vector of self-pairing zero. Under the hypothesis
`IsAnisotropicDiagonal`, that vector vanishes. This gives a uniform packing
neighborhood for the family of transformed lattices.
