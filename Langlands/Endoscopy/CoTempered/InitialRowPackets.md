# Length-one packet comparisons for the bounded power row

The generator comparison in AGIKMS (arXiv:2410.13504v3), Lemma 7.2.2(3),
printed pp. 123–124, motivates the length-one insertion used in §7.3.
`InitialRowPacketsStatement` derives its packet inputs on the bounded
assignment used in the scalar induction.

Take a local system at index `G`, the component induction conclusions below
its degree and the early steps at that degree. Restrict the system to the
same degree bound. Assume `StarTablePairings` on this restriction, a tensor
catalog, packet coordinates, ordinary determinants, standard range and a
trivial split degree-zero endpoint. The presentation count and pair
multiplicity statements are inputs.

Use a marked case in the common field and its `StarPowerRow`, including the
row labels, with a Jacquet datum over the canonical extension field. Its
ranks are the dimensions of the Weil basis elements and its segments are
attached twists. The induction tower has cap `G.degree`. Use each class `b`
whose length-one block appears in a good tempered occurrence. Also use the
marked class when the distinguished factor has good type, its Arthur length
is odd and its length-one block is absent from the inducing parameter.

For each such class assume the actual induction counts for `Q.A b` and
`InitialRowPackets.Models`. For every position labeled `(b,1)` at a tempered
key, eligibility on good tempered occurrences coincides with good type for
its catalog block, and `InitialPairRows.Charts` compares the one-factor
presentations to the specified Levis. The models include the split-plane
hypotheses of `InitialPairPackets.Binary` and the induction topology at all
listed Levis of this rank.

The conclusion is `InitialGeometry.Packets` on every used class. It gives
label recognition, bijective pairings, eligibility for a present block,
weighted packet comparison on raising within the cap and on removing a pair,
and unitarity where there is room to raise. The Jacquet and scalar
comparisons using these data are separate steps.
