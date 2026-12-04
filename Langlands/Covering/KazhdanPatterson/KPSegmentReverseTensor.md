# Reversing the segment factors at a fixed central character

Ascending and descending segment words have the same factors with
opposite ordering. At a fixed block the descending member is a real
determinant twist of the ascending member, with exponent
`KPSegment.reverseExponent`. These exponents sum to zero
(`KPSegment.sum_reverseExponent`), since summing over the interval is
invariant under reversal.

A central element of the ambient cover projects to a common scalar.
Every block of the segment shape has the same rank, so the determinants
of these scalar blocks have the same absolute value. The product of
the block twists therefore has value one on the ambient centre. Twisting
the given metaplectic tensor and identifying each resulting factor
with its descending member preserves the prescribed central character
(`IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown`).
This supplies the descending inducing datum used alongside the
ascending datum in Kaplan, Lapid and Zou, Proposition 7.2 (printed p. 1082).
