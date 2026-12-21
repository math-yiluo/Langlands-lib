# Signed normalization on both sides of the parameter swap

`signedNormalization` proves [SignedNormalizationStatement](SignedNormalization.md).
Both cases use the same deduction from `SignedData`, the second endoscopic
character relation (ECR2) for the residual packet, and multiplicity freeness
of that packet.

## From the trace identity to the action

Fix a residual occurrence $k$ and write $c$ for its support class. If another
occurrence has class $c$, its label equals the label of $k$. Injectivity of
the label map then gives equality of the occurrences and hence of their
pairings. This verifies the fibre condition of
[`leviSignedTrace`](../Classification/LeviSignedTraceProof.md). The other
inputs to that theorem are residual ECR2 and the signed lifts, involutions
and product identities in `SignedData`.

In `signedOfSimple` every support class has such a representative $k$ by
definition of support. The trace comparison gives multiplicativity of the
extensions at that class. Together with the unit and translation laws in
`SignedData` this gives `Normalized`. For `ResidualScalars` use the same
comparison at the specified occurrence and the identity Weyl element.
[`ScalarAt.one_apply`](../Classification/LeviSignedActionProof.md) gives
$E_{1,b,c}v=\langle b,k\rangle v$ on the inducing space for every residual
component $b$ and vector $v$.

## The two residual packets

For a tempered residual parameter of degree at most the ambient degree,
`temperedSimple` extracts ECR2 from `TemperedInput`. The bijection from
occurrences to support in `TemperedSubset` makes the label map injective.

For a co-tempered residual parameter, `residualRange` first checks the
range of the induction. With no general linear blocks, the residual key
is the presented key. Otherwise the degree drops by twice the sum of the
block dimensions, which is positive. Thus `inRangeECR` can use the explicit
co-tempered ECR2 hypothesis at the ambient group and the smaller-degree
clause of `PacketInput` in every other case.

Finally `assignedSimple` uses the tempered source of the assigned Aubert
row, which has the same group and degree as the residual key.
[`Swap.old_simple`](../Classification/SwapDerivative.md) carries multiplicity
freeness to the transported source packet. The assignment reindexes its
occurrences by an equivalence and sends each label to its Aubert dual.
Injectivity of duality therefore gives multiplicity freeness of the
co-tempered residual packet.
