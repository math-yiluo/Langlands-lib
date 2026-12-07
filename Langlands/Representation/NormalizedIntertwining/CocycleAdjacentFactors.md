# The two normalizing factors for an adjacent swap

For the adjacent transposition of blocks `i` and `j`, Mœglin and
Waldspurger's normalizing factor in *Le spectre résiduel de GL(n)*, §I.1,
has one inversion pair. The forward and return spectral parameters are
`sᵢ − sⱼ` and `sⱼ − sᵢ`. The corresponding Rankin–Selberg gamma
decompositions involve the L-polynomial of the forward pair and its
dual, and those of the return pair and its dual.

`adjacent_gammaProduct` takes the two cleared gamma decompositions with
the crossed dual L-polynomials as premises. The proof reduces the
normalizing products to singleton products and multiplies the two
equalities. This gives the cleared product identity at every point
where the two premises hold.
