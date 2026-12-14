# Exactness for two adjacent ordinary characters

`IsRankTwoSpecialPair` requires the ordinary principal series sequence
`IsRankTwoLinearSequence` and essential square-integrability of its
subrepresentation. In characteristic zero, `exists_rankTwoSpecialPair`
constructs such a pair for smooth characters with $\chi_0=\chi_1\nu$,
where $\nu$ is the residue-normalized absolute value.

The proof uses the head, socle and square-integrability conclusions of
`rankTwo_linear_segment_factors`. To prove exactness, `rankTwo_segment_binary`
applies `twoSupercuspidalProductStructure` to the twists $\nu A,A$ of a
supercuspidal character line. Their product is reducible with simple proper
factors. The equal-rank binary shape agrees with the length-two uniform
shape, and removing the zeroth twist identifies this product with the
decreasing segment induction.

`HasSimpleProperFactors.exists_exact` takes an irreducible head and an
irreducible socle of such a reducible representation. The kernel of the head
projection is simple by `HasSimpleProperFactors.socle_ker`. Uniqueness of
images in the socle condition shows that the image of the specified socle
embedding equals that kernel. The proof transports these exact intertwiners
along the equivalence from the binary product to the given principal series.
