# Local connectedness of the real points of a smooth real scheme

`Langlands.AlgebraicGeometry.PointTopology.SmoothRealPointsLocallyConnected`
proves `locallyConnectedSpace_smoothRealPoints X`: for a scheme `X` over
`Spec ℝ` that is smooth, the space of real points `RingPoint ℝ X ℝ` with the
Library's scheme point topology `schemePointTopology` is locally connected.

## Proof

Let `p` be a real point and `x` the image of the closed point. By the
definition of smoothness (`Smooth.exists_isStandardSmooth`) there is an affine
open `V` containing `x` on which the structure map is standard smooth, so the
coordinate algebra of `V` has a submersive presentation. The Library regular
chart theorem `Analytic.exists_regularChart_of_standardSmooth` gives a chart at
the lift of `p` to the real points of `V`: a homeomorphism from an open set of
real points of `V` onto an open subset of `ℝ^d`, where `d` is the dimension of
the presentation (it may depend on the point). Open subsets of `ℝ^d` are
locally connected. The real points of `V` form an open subspace of the real
points of `X` (`isOpenEmbedding_schemePointMap` for the open immersion
`openOverι`, with `schemePointTopology_eq_affine` identifying the topology of
the affine piece), so small connected open neighbourhoods of `p` in the chart
source map to connected open neighbourhoods of `p` in `RingPoint ℝ X ℝ` inside
any given neighbourhood.
