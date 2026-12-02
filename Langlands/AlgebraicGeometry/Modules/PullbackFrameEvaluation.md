# Evaluating pullback frames

A frame of a pulled-back module can be evaluated along a further map. The composition comparison identifies the two pullbacks with the pullback along their composite. `evaluateFrame_iterate` follows from associativity of the composition comparison and its compatibility with the pullback of the structure module.

For an isomorphism between two pullbacks, `transportIso` identifies the evaluated source and target along their composite maps. If two evaluations have the same source point, composing the inverse of the first evaluation with the second compares the target fibres. `compareFibres` is this isomorphism. `frameRatio` expresses the evaluation of this construction in local frames, and `equalCompositeUnitAut_eq_evaluateFrames` identifies the difference of two evaluated frames with the canonical equal-composite automorphism. These calculations are used for the finite-point comparison of the two multiplication pullbacks of the Poincaré line bundle in Grothendieck's orthogonality argument, SGA 7 I, Exposé IX, 2.4 a).

For a comparison expressed in frames on two charts, `compareFibres_eq_of_chart_ratio`
compares the two fibre isomorphisms from opposite pairs of points. In each pair
the source frames agree. The target frames are the same across the pairs. The
remaining automorphism of the structure module is the ratio of the two scalar
evaluations of the chart comparison.

The square comparison identifies the evaluations of a frame before and after
pullback. The matching composition isomorphisms cancel when both points agree
on the first map, giving `compareFibres_square`.
