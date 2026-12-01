# The geometric piece of a shuffle

`segment_jacquet_equiv` uses `eq_uniform_of_size_eq` to identify a refinement
whose blocks all have the cuspidal rank with the single segment's uniform
shape. The segment socle supplies an irreducible embedding into the increasing
segment product, so the subrepresentation clause of `SegmentFullJacquetStatement`
gives its increasing Jacquet tensor. If the segment begins at \(\nu^a A\),
`nonempty_cast_segmentFactor_iso` identifies its factor in position \(i\) with
\(\nu^{a+i} A\), where positions start at zero and \(\nu=|\det|\).
It uses `supercuspidalClassRealPowerTwist_add` and realizes the resulting
class equality by `SupercuspidalRep.isoClass_eq_iff`. `externalCongr` tensors
the factor equivalences.

In `pieceEquiv`, divisibility of the source refinement sizes makes all pieces
have the uniform rank. `conjugatesLevi_flatten_uniform` identifies the
conjugated flattened source Levi with the entire target Levi. The equivalence
`wholeLeviGeometricPieceEquiv` reduces the geometric piece to transport of the
refined source Jacquet module.
`RefinedJacquetTensor.localFieldRefinedJacquetTensor` expresses that module as
the external tensor of the normalized Jacquet modules of the two inducing
blocks. After applying `segment_jacquet_equiv` in each block, the nested tensor
is reindexed by `uniformRefinementTensorEquiv` in the target Levi coordinates.

`surviving_piece_equiv` specializes this calculation to the two segments.
`refinementShuffle` supplies the subset of target positions filled by the
first segment. The two `shuffleExponent_refinementTargetIndex` lemmas identify
the exponent in each target block with the initial exponent of the source
segment plus the position in that segment. This identifies the geometric piece
with the actual tensor of `shuffleFactors`.

The increasing segment tensor is Zelevinsky (1980), §3.1, p. 180. The use of
ordered intersection blocks in the geometric piece follows §1.6, pp. 171–172.
