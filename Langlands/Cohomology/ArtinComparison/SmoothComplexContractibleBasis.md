# Contractible neighbourhoods in smooth complex points

Every complex point of a smooth scheme `X` over `ℂ` lies in a smooth affine open of fixed
relative dimension. Complex charts on that affine open give arbitrarily small neighbourhoods
homeomorphic to balls. These neighbourhoods are open in `X(ℂ)`, so the open contractible
subsets form a basis for its topology.

## Results

- `ChartedSpace.exists_isOpen_contractibleSpace_subset`: in a charted space `M` modelled on a
  real normed space `E`, every neighbourhood `W` of a point `x` contains an open neighbourhood
  `N` of `x` that is contractible as a subspace. Let `e` be the chart at `x`. The image under
  `e` of `source(e) ∩ interior W` is open and contains `e x`, so it contains a ball around
  `e x`. Take for `N` the image of that ball under `e⁻¹`. It is open and lies in `W`, and `e`
  restricts to a homeomorphism of `N` with the ball, which is convex and hence contractible
  (`Convex.contractibleSpace`).
- `exists_isOpen_contractibleSpace_complexPoints`: for `X : Over (Spec ℂ)` with smooth
  structure morphism, every neighbourhood `W` of a point `x` of `complexPoints X` contains an
  open contractible neighbourhood of `x`. The point lies in an affine open `V` on which the
  structure morphism is smooth of some relative dimension `n`
  (`exists_affineOpen_smoothOfRelativeDimension` in `SmoothComplexLocallyConnected`). The
  complex points of `V` are an open subspace of `X(ℂ)` (`isOpenEmbedding_schemePointMap`), and
  `x` lifts to them (`openPointLift`). On the affine scheme `V` the point topology is the
  topology used by the complex charts (`schemePointTopology_eq_affine`), which make `V(ℂ)` a
  charted space modelled on `ℂ^n` (`smoothAffineChartedSpace` in
  `PointManifold.Analytic.SmoothAffineManifold`). The previous result gives the neighbourhood in
  `V(ℂ)`, and the open embedding carries it to `X(ℂ)`.
