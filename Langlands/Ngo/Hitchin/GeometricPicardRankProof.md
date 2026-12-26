# Comparing ranks over the geometric curve

`geometricPicardRank` proves `GeometricPicardRankStatement`. The proof
combines the kernel and normalization arguments of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§4.9 and 5.6.

1. Apply `cameralPicardDefectAndSmooth` to the actual disc data and
   disc product. This supplies a smooth representation of the stack
   kernel and gives its dimension as the value of `cameralDelta`.
2. The pullback of the regular parameter is generically regular, so
   its regular open is nonempty. The geometric curve inherits its
   relative dimension, properness and geometric connectedness by base
   change. Apply `unframedPicardOfComparison` on that open, using the
   finite étale section model of the target. Its second conclusion
   applies the stated representability premise to obtain a source model.
3. Local constancy supplies `picardReductionCover` for every choice of
   models. Use `PicardKernelComparison.of_finiteEtale` with the smooth
   kernel and proper neutral target. The two directions of
   `picardAffineRankIff` identify a prescribed affine rank with a
   prescribed global defect. `globalDefect_eq_iff` identifies the value
   of the numerical function and `deltaGeometricPoint` transfers the
   resulting equivalence to membership on the chart.
4. Repeat the comparison for an arbitrary source model. The fixed-model
   form `picardAffineRankComparison` gives the abelian rank and the
   affine rank for this model. At every regular mark,
   `framingProjection_of_mem` constructs the forgetful comparison from
   the same open isomorphism and local constancy. Its `ranks` theorem
   adds exactly the relative dimension of the marking group to the
   affine rank and preserves the abelian rank.
