# The rank-one matrix model of complex projective points

`Langlands.AlgebraicGeometry.PointTopology.ComplexProjectiveMatrixPoints`
identifies the space of complex relative points of `ProjectiveSpace ℂ n`, with
the Library's scheme point topology `schemePointTopology`, with the space of
`(n+1) × (n+1)` complex matrices satisfying `IsRankOneProjection`
(`Langlands.AlgebraicGeometry.PointTopology.ProjectiveRankOneMatrices`).

The matrix model is the complex analogue of the embedding of real projective
space by the symmetric matrices `(x_i x_j)` of unit vectors in the remarks after
Theorem 4 of Łojasiewicz, *Triangulation of semi-analytic sets* (Ann. Scuola
Norm. Sup. Pisa, 1964), printed p. 464 (PDF p. 17); see
`Langlands.AlgebraicGeometry.PointTopology.ProjectiveRankOneMatrices`.

## Main declarations

- `complexProjectiveMatrix n p`: the normalized outer product of the coordinates
  `relativeProjectiveCoordinates n p` of a complex point `p`.
- `complexProjectiveMatrix_vectorPoint`: for the point of a nonzero vector `z`
  the matrix is `normalizedOuterProduct z`, so it does not depend on the chosen
  coordinates; `complexProjectiveMatrix_chartPoint` computes it from the
  evaluated ratios of a chart point.
- `continuous_complexProjectiveMatrix`: the matrix map is continuous for the
  scheme point topology.
- `complexProjectiveMatrixHomeomorph n`: a homeomorphism from the complex points
  of `ProjectiveSpace ℂ n` to the subspace of matrices satisfying
  `IsRankOneProjection`.

## Proof

Coordinates of the same point are proportional, and normalized outer products
of proportional vectors agree. In an affine chart the matrix is a continuous
function of the evaluated ratios. The Library bounded chart pieces
(`boundedChart`, `exists_mem_boundedChartImage`) are compact and their images
cover the projective points, so the preimage of a closed set of matrices is a
finite union of compact images, hence closed in the Hausdorff point space
(`t2Space_schemePointTopology`, using that projective space is separated over
`Spec ℂ`); this proves continuity. The map is injective because equal matrices
come from proportional vectors (`exists_smul_of_normalizedOuterProduct_eq`,
`vectorProjectivePoint_smul`), and surjective onto the projection matrices by
`IsRankOneProjection.exists_normalizedOuterProduct`. The point space is compact
(`normedProjectivePointCompactness_proof`), so the continuous bijection onto
the Hausdorff matrix subspace is a homeomorphism.
