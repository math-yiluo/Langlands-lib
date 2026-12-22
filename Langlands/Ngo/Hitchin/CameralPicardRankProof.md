# Computing the affine rank from the geometric cameral defect

`cameralPicardRank` proves `CameralPicardRankStatement`. Apply
`cameralPicardDefectAndSmooth` to the compatible discs and the product
of local reductions. This gives `HasGlobalDefect` for the value of
`cameralDelta` and a smooth representation of the stack kernel.
The disc data also give affineness of the two groups on the curve and
smoothness of the target.

Use `PicardKernelComparison.of_finiteEtale` with the specified unframed
models, the proper neutral component and the hypothesis on forgetting
a reduction. Now `picardAffineRankComparison` turns the defect calculation
into Chevalley ranks for the specified source. These witnesses give the
comparison and the existential affine rank assertion at the same test.
For any compatible framing projection at a regular mark,
`HasFramingProjection.ranks` gives the correction by the dimension of the
marked group, retaining the same abelian rank.

The regularity condition restricts the application to the stated marks.
The last argument only needs the geometry in `HasFramingProjection`.
The proof does not construct that projection or the normalization map.
