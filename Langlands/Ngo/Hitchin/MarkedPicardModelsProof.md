# The two Picard models on the pointed normalization strata

`Langlands.Ngo.Hitchin.markedPicardModels` proves
[`MarkedPicardModelsStatement`](MarkedPicardModels.md). It combines the
geometric labels of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
(5.3.3) and §§5.4.2–6 (pp. 94–97), with the individual component formulas
used at the start of §5.5 (p. 98). The hypothesis `SplitPicardFormulas`
supplies the descriptions from Proposition 4.10.3 (p. 72) in terms of
characters over the given field, together with compatibility with framed
modifications. The conclusion gives the inputs for interpolation on the
pointed family. It does not assert the existence of the component sheaves.

## A common normalization and the labels

`cameralNormalizationRepresentability` gives a universal normalization over
the generically regular base before any choice of mark. For each rational
mark, `pointedStratification` gives `HasNormalizationStrata` for its
pointed pullback. Fix a frame and **any** radicial stratification of this
pullback. `pointedMonodromy` gives a monotone labelling by pairs of
subgroups. Its geometric clause computes each pair on the normalized split
cameral curve at the specified lifts of the mark.

## Evaluation on a test curve

Write \(S\) for the pointed space, \(c\) for the parameter on it and
\(z\) for the fixed mark over \(S\). By `MarkedSplitCameralProof.pointed_value`,
the toral coordinate \(b\) lifts the value of \(c\) at \(z\), and the
section defined by \(z\) lies in the regular open. For a geometric point
\(p\) of \(S\), the specialized mark in a framed modification is
`testProjection S (Over.mk p.s) ≫ z`. The two projections of the curve
family show that its section maps to the original section composed with
\(p\). Consequently evaluation commutes with this pullback (`test_value`),
and the specialized mark remains regular (`test_regular`).

The toral lift on the test curve is therefore \(b\circ p\). If \(r\) is
the chosen frame, the family frame is the composite of the structure map
of \(S\) with \(r\). Associativity identifies its specialization with the
frame in `IsPointedMonodromy.geometric`. This lets `models_of_monodromy`
apply both formulas to the same pair at the stratum containing the image
of the closed point of the geometric test.

## Geometry of the two groups

`regular_fiber` uses `geometricallyConnected_fiberBaseChange_iff` for the
restriction to the regular open and the pullback along the parameter.
Applying the same criterion to the section gives geometric connectedness
of the full group at the mark. For the neutral group, `smoothStructure`
and uniqueness of the relative identity component give geometrically
connected fibres everywhere, hence also at the mark.

The full group remains affine by base change. For the neutral group the
proof only needs affineness on the individual geometric curves. Each is
smooth, proper and geometrically connected over a field, hence Noetherian
and irreducible, with dimension at most one. Its regular open contains the
specialized mark, and the full group has connected residue fibres on that
open. The neutral inclusion remains a relative identity component after
base change. Now `relativeIdentityComponent_affine` gives the required
affineness on the curve.

## Choosing the component maps

For each model, `model_of_formulas` supplies the affineness proof to
`SinglePicardFormula` at every geometric point and chooses the resulting
surjections. The same choices give both `MatchesGeometricModifications`
and `HasDualImage`. For the neutral model the image consists of the
characters fixed by the second subgroup of the label. For the full model
the first subgroup must also lie in \(W_0(\kappa)\). The construction uses
the given charts and rigidified representations, and retains the chosen
frame, stratification and monodromy labelling.
