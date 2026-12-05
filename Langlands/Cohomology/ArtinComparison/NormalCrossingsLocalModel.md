# Complex charts at a strict normal crossings boundary

Let `j : X ⟶ R` be an open immersion of complex schemes satisfying
`IsStrictNormalCrossingsComplement j`. The module proves that around every complex point of
`R` there is a polydisc chart in which `X(ℂ)` is the complement of a union of coordinate
hyperplanes. It also characterizes holomorphic functions at a point of the chart on either
scheme as germs of analytic functions of the translated coordinates.

The chart implements the local coordinate reduction in SGA 1, Exposé XII, proof of
Théorème 5.1, step c) (printed p. 253 of the recomposed edition, arXiv:math/0206203v2). Its
algebraic input is the étale coordinate presentation in `IsStrictNormalCrossingsComplement`.
The analytic input is `EtaleCoordinateValues`, which supplies coordinates and expresses the
values of any local regular function as an analytic function of those coordinates.

- `mem_range_complexPointMap_iff` identifies membership in the image on complex points with
  the underlying scheme point lying in the image open. The reverse implication lifts the
  rational point through that open and the isomorphism furnished by the open immersion.
- `mem_range_iff_etaleCoordinateValues_ne_zero` evaluates the local equation of the divisor.
  Evaluation at a point of the coordinate open preserves the product of the boundary
  coordinates, so the basic open where this product is invertible is the locus where each
  factor has nonzero value.
- `pullbackCoords` pulls the coordinate sections back to the inverse image of the
  coordinate open. `etale_pullbackCoords` uses composition of étale morphisms, and
  `etaleCoordinateValues_pullbackCoords` uses naturality of local section values.
- `isComplexAnalyticAt_iff_of_etale` expresses the finitely many regular section values in
  `IsComplexAnalyticAt` as analytic functions of the étale coordinates. Composing with an
  analytic function of these values and translating the coordinates preserves analyticity.
  For the converse, the coordinates themselves supply the required sections.

`NormalCrossingsChart j r` records the resulting open partial homeomorphism near `r`, a radius,
the indices of the boundary hyperplanes, and the two germ characterizations.
`nonempty_normalCrossingsChart` starts with an étale coordinate chart. It chooses a polydisc
around the coordinate value of `r` on which the boundary coordinates nonzero at `r` stay
nonzero, then translates that polydisc to the origin. The remaining boundary coordinates vanish
at the center, so their vanishing loci become coordinate hyperplanes through the origin.
