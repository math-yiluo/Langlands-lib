# The split model of a Weil-restricted norm-one group

Let $E/k$ be a finite separable extension of fields and $n$ a positive
integer. Write $Q$ for the affine Weil restriction to $k$ of the
reduced-norm-one group of $M_n(E)$.
`Langlands.GroupScheme.WeilMatrixNormOneRankStatement` asserts that $Q$ is
quasi-split and has split rank $n-1$.

The statement is an internal consequence of the special linear description
of the split norm-one group, the criterion for quasi-splitness by a toral
centralizer of a split torus, and the compatibility of that criterion with
Weil restriction. The rank formula combines `AffineWeilSplitRankStatement`
with `CentralSimpleUnits.MatrixNormOneSplitRankStatement` applied to $E$
as a division algebra over itself. The value $n-1$ is also the index of the
trace decomposition for a corresponding division algebra of degree $n$.
