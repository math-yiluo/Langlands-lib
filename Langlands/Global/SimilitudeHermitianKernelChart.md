# Special unitary kernels in Hermitian matrix coordinates

Let \(\sigma\) be an algebra involution, let \(H\) be an invertible Hermitian
Gram matrix, and let the ring chart carry \(\sigma\) to \(x\mapsto
H^{-1}x^\ast H\). For a unit, the equation \(x\sigma(x)=1\) is equivalent to
\(\sigma(x)x=1\). In the chart, left multiplication by \(H\) converts the
second equation into preservation of the Gram matrix. This is
`preserves_chart_iff`.

The equivalence `specialUnitaryChartEquiv` uses the actual subgroup of
similitudes cut out by multiplier one and determinant one in the chart. It
maps the underlying unit through the ring equivalence. Given a determinant-one
isometry, the inverse chart gives a unit that can be paired with multiplier
one. The multiplier is fixed on the subgroup, so equality of underlying units
gives equality of the original elements. The value of the equivalence on a
matrix entry is obtained directly from the ring chart.
