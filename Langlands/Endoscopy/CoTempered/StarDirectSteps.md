# Component packet steps with an initial equation on the matched row

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §§7.2–7.6, separates the almost supercuspidal case of (⋆) from an argument using first derivatives and three configurations of blocks. This module isolates the interface at which an independent proof of the initial case enters the packet induction.

`StarDirectModels` is a condition on the system, group, common field, Aubert family and Weil label type. Given a packet case with surjective Weil labels and a choice of row labels, it requires a Jacquet datum with `StarSegmentGeometry`. In particular the geometry uses actual multiplicities for the derivative diagrams and the one-pair data at a vanishing odd power. For every matched `StarPowerRow` whose operators have those multiplicities, one choice of parabolics $P$ must provide all of the following.

* If the case is almost supercuspidal for $P$, the scalar equation `c.X.D.Equation` holds.
* Otherwise there is a first derivative model at the matched occurrence.
* `JacquetRecursion` gives the comparisons for the even and odd cases on this row, with its endpoint alternative.
* In the non-initial mixed case the `StarPacketMixed` comparison holds.

This formulation permits an initial argument using only the support relevant to the occurrence. It imposes no rank-one splitting condition on all columns of an induction operator.

`StarDirectStepsStatement` assumes the row and power lemmas, the component tempered input, table pairings, spectral range, common field and row models, a bijection of the label type with the field labels, and `StarDirectModels` on the system cut at the ambient degree. It concludes existence of `StarPacketSteps` on that cut for every case in the field scope. This is a conditional reduction. It neither supplies the initial equation nor constructs the geometric data.
