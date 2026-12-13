# Matrix coordinates with scalar factors

For a finite family of square matrices and a matching family of scalars over a commutative ring, `combine` places all of them on a single block diagonal, using singleton blocks for the scalars. This injective monoid homomorphism commutes with change of coefficients.

The weights on a matrix factor are the negatives of the natural pairing of its code with its row labels. Scalar weights are distinct and positive. The pairing is injective, so the Levi support condition says precisely that the matrix is assembled from a tuple whose entries between different labels vanish. `exists_of_mem_levi` applies this observation to a unit and its inverse, using inverse closure of `GeneralLinear.blockLeviSubgroup`. Injectivity of `combine` then gives the two inverse equations on the extracted tuples.

Taking row numbers for the labels gives `regular`. Strict increase of the pairing in the second variable makes these weights strictly decreasing in each matrix. Thus the general linear diagonal, parabolic and identity-limit equations of `Dynamic.GeneralLinear` become the diagonal, upper triangular and upper unitriangular equations in each factor. In the last case the scalar components also equal one. These are entrywise consequences of Mathlib's block diagonal and partitioned matrix formulas.
