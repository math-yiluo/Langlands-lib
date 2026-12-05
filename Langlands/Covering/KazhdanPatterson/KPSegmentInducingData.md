# Inducing data for segment constituents

The Hilbert pairing and its inverse are skew-symmetric, and their radical
is the group of `n`-th powers. Together with the torus law of the
Kazhdan–Patterson cocycles, this gives `exists_kpSegmentInducingTensor`.
For a segment with an irreducible base and any block comparison, each
member is irreducible because a real determinant twist preserves
irreducibility. The determinant-power tensor acts by scalars on its
intersection with the ambient centre. That action extends to a compatible
central character (`exists_compatible_coveredLeviBlockPowerTensor`). The
existence statement for metaplectic tensor products then yields an
ascending inducing tensor at that character.

The section `Constituents` holds for any cocycle family. Given an ascending
tensor, reversal (`IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown`)
gives a descending tensor with the same central character. These are the
two inducing data in the constituent formulas of Kaplan, Lapid and Zou,
Proposition 7.2. From the socle part of those formulas,
`IsKPSegmentHead.exists_kpSegmentSocle` gives a socle at the character of
any head. From the head part, `exists_kpSegmentHead_of_tensor` and
`exists_kpSegmentHead_of_inducingTensor` give a head of the segment.
