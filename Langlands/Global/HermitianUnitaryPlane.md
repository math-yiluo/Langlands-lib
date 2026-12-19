# The unitary group of a diagonal adjoint as a stabilizer

Suppose a diagonal chart for $\tau$ has coefficients $d$ indexed by
`Option ι`. Write $a=d(\mathrm{none})$ and $c_i=d(\mathrm{some}\ i)$.
For $b+\theta(b)=a$, `IsDiagonalChart.planeEquiv` identifies `τ.unitary`
with the stabilizer of $(0,1,-\theta(b))$ in the isometries of the extended
frame with coefficients $c$. The vector has level $-a$ by
`planeLevelVector_level`. Hence the ambient group depends only on the
common coefficients and the involution on the coefficient algebra.

The equivalence composes `IsDiagonalChart.isometryEquiv` with
`planeStabilizerEquiv`. In `planeCoordinates`, it acts by the chart
matrix on the first factor and by the identity on the last one. This is
`planeEquiv_apply`.

For scalar extensions of a rational chart, `extendedFrameTensor s` tensors
each coordinate on the left with the same scalar $s$. The trace equation
extends with $b$ replaced by $1\otimes b$. Substitution into the formulas
for `planeDecomposition` shows that the coordinates commute with tensoring.
Combining this equality with `isometryEquiv_extendUnitary` proves
`planeEquiv_extendUnitary`, the compatibility of the stabilizer action
on these tensors with the action of rational unitary elements.
