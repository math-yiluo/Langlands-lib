# Principal transfer for a family of pinned mixed charts

The mixed comparison in [AGIKMS §7.6, proof of Lemma 7.6.2](https://arxiv.org/abs/2410.13504v3)
uses the smaller mixed parameter in case (c). The following internal
criterion handles a pair of keys of the [family of distinct rows](MixedImageFamily.md).
The row context fixes the field extension, involution, Whittaker character
and correspondence. A list of blocks at the source is swapped at the
target. Both charts use the same normalized matching datum.

`MixedPinnedFamily.AtKeys` keeps the rational charts, ordinary cuts at
component zero, relabelling, component action, measures and local matching
parameters. It requires the geometric operator labels on those same
ordinary cuts. If any GL row pair exists, choose one pair, a
[pinned realization](MixedCoordinateChange.md) of that pair and block
Levis with matrix rays on its source complex. The symmetry realizes the
chosen component action. Reverse descent on the invariant image is
required at every pair of keys. Only a marked pair requires forward
coverage and involutivity of the rational twist.

`Rows` records both GL matching properties. Its `positive` field takes a
construction of a row pair from these properties and returns `PositiveRows`.
Thus the tempered and mixed constructions of the pair can be applied
separately. The conclusion includes the scalar square and principal
comparison for every row pair.

`AtKeys.inputs` assumes `Lemmas` and equality of the specified duality
with that of the geometric operators. It gives `Rows`, projected principal
matching at the source and, at a marked target satisfying ECR1, a
nonvanishing matching test. The proof uses the following steps.

1. In the rational case the connected chart implication supplies the
   induction, standard coordinates and conjugate cuts. In the positive
   even orthogonal case identify the operator model with the extension
   model, apply the extension implication and use the standard coordinates
   included with the labels.
2. Forgetting coordinates gives both GL matchings. Once these supply a
   pair, take the given matrix rays at a single pinned realization.
   Combine them with the ordinary conclusions to apply
   [`MatrixData.positive`](MixedPinnedPrincipal.md). This uses terminal
   sign independence on the charts and `terminalSquare`.
3. `mixedSourceMatching` gives the local germ conditions. The chart
   implication, trace invariance and symmetry give the projected source
   comparison. At a marked target, conjugate the continuous rational twist
   by the target chart to get a continuous involution. Apply `extended_test`
   and forward matching. ECR1 and the extended value one give detection.

This criterion assumes the cut and chart implications listed in `Lemmas`.
It neither constructs the matching geometry nor asserts that a row pair
exists without the stated input to `Rows.positive`.
