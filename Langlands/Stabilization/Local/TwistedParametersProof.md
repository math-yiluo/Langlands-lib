# Proof of localization by regular matching

`twistedParameters` proves
[`TwistedParametersStatement`](TwistedParameters.md). It derives
compatibility with clopen cutoffs from `MatchingLabels`, which compares
the source and target parameters only along regular matching rows.

For a fixed rational conjugator downstairs, compare the parameter
and its conjugate after pullback to the auxiliary group. Both functions
are continuous. Their equalizer is closed since the parameter space is
Hausdorff, and it contains every regular point by the stable parameter
condition applied to that point twice. The auxiliary group is connected
reductive and its twist geometrically inner. Thus
`TransitionDensity.dense_regular` gives equality upstairs, and
surjectivity of the projection gives invariance downstairs.

To compare cutoffs, take a representative of the ordinary source class.
Stable local constancy and density of the strongly regular matching rows
give determination on those rows. At one such row the source parameter
is constant on all contributing regular points with value the target
label. If this label is in the clopen set, `row_congr` shows that the
cut leaves the row unchanged. Otherwise `row_zero` gives zero. These
are the two cases of applying the target cutoff after transfer.

The resulting `LeviParameters` have exactly the given target labels.
For a finite set \(S\), [`twistedLift`](TwistedLiftProof.md) lifts a
geometric distribution supported over \(S\) to stable geometric inputs
supported over the same \(S\). Conversely, `LeviTransfers.image` gives
geometricity of the sum of the transfers. Expand the sum by
`weightedFamilySum_apply`. The
[supported transpose](../../Endoscopy/GeometricTransfer/Transpose.md)
applied to each test transfer puts each summand in the source submodule
supported over \(S\). Closure under finite sums gives the result.
