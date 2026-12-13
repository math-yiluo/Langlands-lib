# Regrouping the unitary chart by place

`cmSplitH` and `cmSplitG` are the topological group isomorphisms induced by
`cmLabel` on the linear group and on the unitary group. They implement the
product decomposition needed in the subgroup comparison of Clozel (1990),
§6.1, pp. 282–285.

Reindexing the matrix product and currying the dependent functions gives a
multiplicative homeomorphism. Passing to units gives `cmSplitH`. The adjoint
uses the same Hermitian matrices and conjugation in each fibre, so the map
preserves the inverse-adjoint twist and hence the twisted norm. Restriction
to the fixed groups gives `cmSplitG`. Integrality of the matrix and its
inverse and separability of its characteristic polynomials can each be
checked in the fibres since the labels exhaust the chart. Finally, a linear
conjugator restricts to a family of conjugators, and any such family gives
a conjugator by the inverse homeomorphism.
