# Weighted displacements in the plane stabilizer

For an algebra chart $e$ and a diagonal matrix $K$ of units, `gramRows`
returns the entries of $K e_S(x)$ over a commutative rational algebra $S$.
It is linear and injective, by cancellation of each diagonal entry and
injectivity of `tensorMatrixChart`.

`IsWeightedGramChart` describes an auxiliary chart $f$ and diagonal $d$ for
which $f_S(z)=K e_S(az)\operatorname{diag}(d)$ in every scalar extension.
The unit factors and $a$ in this formula are extended from the rational
algebra. `isWeightedGramChart_dual` obtains this condition from
`tensorMatrixChart_dualGram` when $K e(a)$ is the diagonal of units defining
the dual chart, and $d$ consists of its inverse entries.

`IsFrameAdjoint.planeFactorEquiv` identifies the local line group with the
plane stabilizer by composing the adjoint identification with the diagonal
chart on the plane. `linePlaneEquiv_apply` shows how this computes the two
components of the adelic equivalence.

For a line element $g$, `IsWeightedGramChart.displacement` applies
`IsDiagonalChart.planeEquiv_displacement` to the matrix $K e_S(a(g-1))$.
The function `planeBlockEntries` tests the displacement on coordinate
columns built by `planeTest`, retaining the coordinates selected by
`planeRead`. When the test multipliers invert the diagonal block,
`IsWeightedGramChart.blockEntries` recovers all entries of the weighted
matrix by `planeDualColumn_test` and evaluation on single columns.
