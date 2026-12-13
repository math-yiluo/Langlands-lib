# Segment heads and essential square-integrability

`Langlands.AllFieldBZ.segmentHeadSquareIntegrable` proves the five clauses of
`SegmentHeadSquareIntegrableStatement`. It applies `segmentHeadSquareIntegrableReduction`
to `Classification.inductionEndpointCriterion` and `Classification.orderedSpecialEmbedding`,
specializing both to fields and representation spaces in `Type`.

For an essentially square-integrable irreducible of positive rank, the ordered embedding
must have exactly one block. With two or more blocks, the strict endpoint inequality
would contradict the order of the inducing characters. Conversely, the reduction computes
the characters on the Jacquet modules of a segment head to verify that inequality.
The endpoint criterion then gives essential square-integrability.

For a segment of length $m$ with base $\rho$, the absolute-value twists are trivial
on roots of unity, so the scalar action on the head there is $\omega_\rho^m$.
The reduction also identifies any two heads of the same segment up to equivalence
and supplies a head for each segment. See [the reduction](SegmentHeadSquareIntegrableReductionProof.md)
for the character computation and the two directions of the classification.
