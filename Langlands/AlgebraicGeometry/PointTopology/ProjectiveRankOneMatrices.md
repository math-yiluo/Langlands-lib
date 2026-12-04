# Normalized rank-one projection matrices for complex projective coordinates

`Langlands.AlgebraicGeometry.PointTopology.ProjectiveRankOneMatrices` describes
the lines of a finite-dimensional complex coordinate space by Hermitian
projection matrices, with polynomial equations for their image. `V` is a finite
index type.

## Main declarations

- `coordinateNormSq z`: the sum of the squared absolute values of the
  coordinates of `z : V → ℂ`; `coordinateNormSq_pos` (positive for `z ≠ 0`) and
  `coordinateNormSq_smul`.
- `normalizedOuterProduct z`: the matrix with entries
  `z i * star (z j) / coordinateNormSq z`; `normalizedOuterProduct_smul` shows
  that it is unchanged when `z` is multiplied by a nonzero scalar, and
  `continuous_normalizedOuterProduct` that it is continuous on nonzero vectors.
- `IsRankOneProjection P`: `P` is Hermitian (`star (P i j) = P j i`), has trace
  one, and all its two-by-two minors vanish (`P i k * P j l = P i l * P j k`).
- `isRankOneProjection_normalizedOuterProduct`: normalized outer products of
  nonzero vectors satisfy these equations.
- `IsRankOneProjection.eq_normalizedOuterProduct_column` and
  `IsRankOneProjection.exists_normalizedOuterProduct`: conversely, every such
  matrix is the normalized outer product of one of its columns at a nonzero
  diagonal entry, hence of a nonzero vector.
- `exists_smul_of_normalizedOuterProduct_eq`: two nonzero vectors with the same
  normalized outer product are proportional by a nonzero scalar.

## Proof

Rescaling a vector rescales the outer product and the normalizing sum by the
same positive square norm. For a matrix satisfying the equations, trace one
gives a nonzero diagonal entry; the minor identities express every entry
through the column at that entry, and the trace identity shows that this entry
equals the normalizing sum of that column. If two nonzero vectors give the
same matrix, comparing the column at a nonzero coordinate of the first vector
exhibits the scalar relating them.

In the remarks after Theorem 4 of *Triangulation of semi-analytic sets* (Ann.
Scuola Norm. Sup. Pisa, 1964), printed p. 464, Łojasiewicz embeds real
projective space by sending the line `ℝx`, with `∑ x_i² = 1`, to the symmetric
matrix `(x_i x_j)`. The normalized outer product here is the complex analogue
of that construction: complex lines are sent to Hermitian matrices, with the
conjugate in the second factor, and the identities above describe the image by
polynomial equations in the real and imaginary parts of the entries.
