# Comparing the ordered inductions on a packet table

`OrderedAnalysisStatement` is an internal reduction for the use of the
Aubert comparison in AGIKMS §6.5. It gives `OrderedSwap.ChartAnalysisData`
for a single family `U` on the table of a local system at a fixed index
`G`. The packet labels used throughout are the ones assigned by `U.J`.

`OrderedAnalysis.Data` identifies this duality with that of the models
`M`. It supplies ordered cuts with their original rows, regularity and
terminal terms in the even orthogonal case of positive degree, and operator
realizations for the co-tempered presentations in range. For a presentation
`p` and a presentation `q` of the original row with matching residual and
swapped general linear blocks, it also supplies an operator realization
for `q` when `p` has one block. For every assigned residual equivalence,
`Compare` requires one of two comparisons of the inductions.

* The index-two comparison uses `OrderedDescent.Comparisons` for the
  specified reflection and models.
* The connected comparison uses `OrderedConnected.Comparisons` in a
  rational realization over the field of the operator data. Its dual must
  agree with the dual of those same models.

The conclusion includes terminal determinant pairs and `MatchedInductions`
for the presentations above. The one-block normalization on the original
side is to follow from the tempered residual inputs and signed action.
The hypotheses include `PacketInput`, `ComponentTemperedInput`, the trivial
endpoint, tempered even action, assignment for `U`, and the transfer,
normalization and comparison results listed in `OrderedAnalysis.Lemmas`.
The existence of the geometric and operator data in `Data` remains a
separate hypothesis.
