# Vector representatives of relative projective points

`Langlands.AlgebraicGeometry.PointTopology.ProjectiveVectorPoints` (namespace
`Langlands.AlgebraicGeometry.ProjectiveSpace`) passes between nonzero vectors in
`K^(n+1)` and the `K`-valued relative points of the Library's projective space
`ProjectiveSpace K n` over a field `K`, viewed over `Spec K` through
`projectiveSpaceToSpec K n`.

## Main declarations

- `vectorSchemePoint n z hz`: for a nonzero `z : Fin (n + 1) → K`, the morphism
  `Spec K ⟶ ProjectiveSpace K n` given by evaluation of the graded coordinate
  ring at `z` (`Proj.fromOfGlobalSections`).
- `vectorSchemePoint_eq_chartPoint`: at any coordinate `j` with `z j ≠ 0` it is
  the chart point given by the ratios `z i / z j` (`chartPoint`,
  `coordinateChartMap`).
- `vectorProjectivePoint n z hz`: the same point as a relative point
  `RingPoint K (Over.mk (projectiveSpaceToSpec K n)) K`;
  `vectorProjectivePoint_left` and `hasCoordinates_vectorProjectivePoint` (its
  homogeneous evaluations are those of `z`).
- `relativeProjectiveCoordinates n p`: for a relative point `p`, its chart
  coordinates normalized at a chosen nonzero coordinate (Library
  `pointCoordinates`); `relativeProjectiveCoordinates_ne_zero`,
  `vectorProjectivePoint_relativeProjectiveCoordinates` (the vector recovers
  `p`) and `hasCoordinates_relativeProjectiveCoordinates`.
- `vectorProjectivePoint_smul`: multiplying `z` by a nonzero scalar does not
  change the point.

## Proof

The unit-chart formula `fromOfGlobalSections_eq_unitChart` writes the evaluation
point in the chart of a nonvanishing coordinate as the localized evaluation of
the coordinate ratios, which gives `vectorSchemePoint_eq_chartPoint`. Conversely
the chart comparison `chartPoint_coordinateChartMap` shows that the ratios of a
point in its chart recover the point. A nonzero scalar does not change any
ratio in a chart where both vectors are nonzero.
