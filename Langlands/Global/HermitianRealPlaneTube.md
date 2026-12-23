# Plane tubes at the real place

`IsFrameAdjoint.realPlaneExp` takes a real skew coordinate to a line
isometry by `lineExp`, then embeds it in the plane group via
`planeFactorEquiv`. It is continuous, takes zero to the identity, and
maps the neighborhood filter there to the neighborhood filter within
the stabilizer. The filter statement uses `lineExp_nhds`, the local
equivalence and the embedding of the stabilizer as a subgroup.

Multiplying this family on the right by `realPlaneSection` gives orbit
rectangles with the specified real fiber measure by `isOrbitTube_realPlane`.
For a weighted Gram chart, `IsWeightedGramChart.isTubeChart` also proves
the neighborhood and size properties of `IsTubeChart` at the central
section parameter $(0,0,1)$.

The observation uses `planeBlockEntries` on test columns weighted by the
inverse of the common diagonal block. The section leaves their read
coordinates unchanged, and fixes them entirely at the central parameter.
Thus the product displacement in these coordinates comes from applying
the stabilizer displacement to the moved test vectors. By
`IsWeightedGramChart.displacement` this is matrix evaluation on their
`planeDualColumn` coordinates. These columns vary continuously and give
the standard basis at the center.

The derivative of the line displacement in skew coordinates is
`frameBallLine`, which multiplies the skew vector on the left by the
inverse line coefficient. The weighting cancels this coefficient, giving
`gramRows` applied to `frameBallSkew`. This is injective and depends only
on the reference weights, the reference algebra chart and the chosen skew
coordinates. `IsTubeChart.of_columns` therefore gives a size observation
common to all line parameters with these data and the same diagonal block.
