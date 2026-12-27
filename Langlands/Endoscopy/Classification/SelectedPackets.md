# Local packet relations and positive forms in arbitrary degree

This module combines the [pure ranges](FirstMixedPackets.md), [selected mixed tests](SelectedMixed.md) and [induction with a spanning family](SpanningInduction.md). It is a deduction for the packet and unitarity steps of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10. There is no degree bound.

## The scalar relation

`ALIR.scalar_of_free` derives the scalar intertwining relation at a multiplicity-free key from ECR2 and the distributional intertwining relation. In a splitting given by compatibility, each summand carries a scalar independent of its embedding, by Schur's lemma and distinctness of the labels. Expand the trace in these scalars and reindex the packet expression by the marked summands. Their difference vanishes on every test. Compose [independence of the table character functions](LocalIndependence.md) with the injection from summands to labels to conclude that every difference of coefficients vanishes. This argument works for the table measure without a separate regularity hypothesis.

## Combining the ranges

`PureRange.selected` obtains `SelectedPacket` at any given parameter. It records point and row versions of the local relations, constancy of the pairing on labels, the scalar action, unitarity in the tempered case and a normalized assigned induction in the mixed case outside the distinct good locus.

The co-tempered range supplies the scalar action directly. For remaining tempered parameters use `ALIR.scalar_of_free`. In the mixed case `MixedAt` allows the selected induction criterion or, at a distinct good parameter, the identity model and an assigned isolation with comparisons on single matching pairs. In the latter case no proper presentation is needed. The trivial endpoint comparison in `PureRange` converts between the point and row versions.

## Positive forms

`SelectedPacket.positive` reduces unitarity to proper parameters and the earlier global fibre. A non-tempered parameter of distinct good type has positive degree, so the fibre and ECR2 give the unitary models there.

For a p-adic field, `SelectedPacket.unitary` uses the conclusions in smaller degrees and the linear factor data in `TowerStrings` on proper parameters. In the mixed case the assigned decomposition above and the Speh quotient calculation give positive forms by normalized induction. Only the remaining proper co-tempered case takes the ordinary induction trace statement and a spanning induction as inputs. These implications require neither a spectral conclusion nor a global fibre for any other parameter at the same degree.
