# Square charts for triangular multiplication and conjugation

Write `p` for an invertible upper triangular matrix, `k` for an invertible
matrix, and `t` for a fixed invertible parameter. Choose distinct entries of
`k`, indexed by the strictly lower positions of a matrix. The source of
`triangularConjugationChart` lists the upper entries of `p`, the chosen
entries of `k`, and the remaining entries of `k`. Its output lists the upper
and strictly lower entries of `p k⁻¹ t k`, then repeats the remaining entries
of `k`.

Over a complete nontrivially normed field the map has a strict derivative
at these invertible factors. With `a = k⁻¹ t k`, and with matrix increments
`Y` for `p` and `X` for `k`, the matrix component is
`Y a + p (a (k⁻¹ X) − (k⁻¹ X) a)`. The derivative repeats the complementary
entries of `X`. The proof differentiates matrix inversion and multiplication
in the finite matrix algebra and composes with the linear coordinate maps.

This calculation uses the multiplication and conjugation map of Harish-Chandra,
*A submersion principle and its applications* (1981), §3, printed p. 97.
The averaging argument uses the map in §4, printed pp. 98–99, and in
Theorem 4 of §5, printed pp. 101–102. Left triangular multiplication is
suited to left invariance of the spherical function. The square extension retains the
complementary entries to express the submersion in coordinates of equal
source and target dimension.
