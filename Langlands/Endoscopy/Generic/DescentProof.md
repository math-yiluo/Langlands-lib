# Proof of strict descent for a nonidentity component

`Langlands.Endoscopy.Generic.splitDescent` proves `SplitDescentStatement`
for a supplied `P.Split s` under `TwistDimensions C`, assuming that the
class of `s` modulo `P.family.centralRelations` is nonzero.

`split_blocks` partitions the good occurrences according to the vanishing
of their coordinates and retains both halves of the bad part in the
positive factor. The partition takes place before twisting and counts
repeated occurrences separately.
`split_good_blocks` finds an occurrence on each side. Indeed a binary vector
with no zero coordinate is the central vector, whose image vanishes by
`Packet.GoodFamily.central_zero`. A vector with no nonzero coordinate is zero.

Each selected occurrence contributes a positive summand to its side's degree
because its dimension is the product of two positive dimensions.
`factor_dimension` rewrites the twisted degrees using `TwistDimensions`.
By additivity for multisets, the two twisted degrees sum to the original
degree. Each is strictly smaller than that sum because the other is positive.

If `P` is tempered, every block in either submultiset has Arthur dimension
one. For each block in a twisted parameter, `factor_tempered` finds a
preimage in that submultiset and applies the Arthur dimension clause of
`TwistDimensions`. Thus `TemperedBlocks.sArthur_eq_zero` applies to all
three parameters. The defining sum for each Arthur element is empty since
none of its good blocks has even Arthur dimension.

The argument supplies the strict inequalities for induction on degree in
[Descent](Descent.md), using AGIKMS §§1.5–1.6, pp. 20–22, and the setting
of Corollary D.1.3, pp. 180–181, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
No condition on the size of the product packet enters the proof.
