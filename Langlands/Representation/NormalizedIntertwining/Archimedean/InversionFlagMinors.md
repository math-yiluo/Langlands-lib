# Real inversion cell flag minors

For a trailing set of block rows, the Tits permutation carries those row
indices to the pivot column set. In the corresponding square submatrix of
the Weyl-translated radical element, the rows are signed rows of a principal
submatrix of an upper unitriangular matrix. Its determinant has square one.

On factoring a point of the translated cell as a parabolic times a compact
factor, the determinant of its pivot minor factors into the trailing
determinant of the parabolic factor and the pivot determinant of the compact
factor multiplied on the right by the inverse of the cell translate. The
square of the compact pivot determinant is therefore the reciprocal of the
trailing Gram determinant of the point.

`inversionFlagMinorPolynomial` forms the Gram matrix of the trailing compact
rows after right multiplication by a fixed matrix and restricts it to the
pivot columns. Its determinant is a polynomial in the real flag coordinates.
The determinant of this Gram matrix agrees with the square of the compact
pivot determinant by multiplicativity and invariance under transposition.

`hasInversionWeightMultipliers_neg_two_mul_index` multiplies these polynomials
over the cuts after each block and takes the `ℓ`-th power. The real compact
weight formula identifies the result on the cell with the exponents `-2ℓi`.
Smoothness, left parabolic invariance, and compact finiteness follow from
the flag polynomial results. The cell uses the coordinate radical and Weyl
representative of `IsIntertwiningIntegral` in `Archimedean.Basic`. The
determinant twists and the permutation of the blocks follow
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1, pp. 606–607. [Article](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0.pdf#page=3)
