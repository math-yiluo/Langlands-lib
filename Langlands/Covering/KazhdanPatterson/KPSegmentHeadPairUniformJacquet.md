# Uniform Jacquet lengths of products of segment heads

For a segment of cuspidal rank \(q\), `IsKPSegmentHead.kpJacquetLength_eq_one`
gives Jacquet length one on any shape with all block sizes \(q\).
The shape is the segment's cuspidal shape, by uniqueness of the uniform
shape. The head realization as a socle of the reversed segment gives the
irreducible Jacquet tensor of the segment members in decreasing order.

`KPMultisegmentOrdering.repLength_uniformJacquet_of_isCosocleProduct`
applies to a nonempty ordered product of segment heads of common cuspidal
rank \(q\) and positive total degree. It assumes the covered product calculus,
the head realization as a reversed socle, and the Jacquet length formula
for metaplectic tensors in the fixed family. The proof uses
`cuspidalFactorsDown` for the decreasing member family and the trivial
comparison cochains supplied by the calculus. These data identify the
inner Jacquet modules as irreducible tensors and put the inducing tensor in
the relative cuspidal range. The tensor length formula gives length one for
its relative Jacquet module. The covered geometric lemma therefore computes
the normalized uniform Jacquet length by counting whole-target-block
representatives.

`KPMultisegmentOrdering.ofPairFactors` places two rank-dependent factors on
the two blocks of `ofPair`. With segment heads as factors,
`ofPair_isCosocleProduct` transports the pair tensor to that block shape and
identifies the pair induction as an ordered product of heads.
`IsKPPairProduct.kpJacquetLength_eq_choose_of_segmentHeads` then gives
\(\binom{a+b}{a}\) on any uniform shape of rank \(q\), where \(a\) and \(b\)
are the positive lengths of the two segments. The two coarse blocks have
sizes \(aq\) and \(bq\). A representative is counted by choosing the \(a\)
fine blocks carried into the first coarse block.

The proof uses Kaplan, Lapid and Zou, *Classification of irreducible genuine
representations of the metaplectic cover of \(\mathrm{GL}_r\) over a
non-archimedean local field*, Propositions 5.1, 5.7 and 7.2.
