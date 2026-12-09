# Centralizer model points on split charts

The split chart over a coefficient algebra \(S\) has upper matrix factors and
one multiplier factor. The algebra of these factors commutes with extension
by an affine test algebra \(R\). On each matrix entry the comparison is
\(r\otimes(a\otimes s)\mapsto a\otimes(s\otimes r)\); the multiplier uses the
tensor flip. The entrywise formulas give naturality under coefficient
and test-algebra maps.

An affine test of the centralizer model is a twisted centralizer subgroup
of the chart point group over \(S\otimes R\). The chart carries its distinguished
point to the unit obtained by scalar extension, and the coefficient twist
to the induced automorphism of the tensor product. A twisted centralizer of
units is the unit group of the twisted centralizer algebra. The twisted
centralizer algebra commutes with the extension by \(R\), and its inclusion
in the ambient chart algebra identifies the two coefficient-change maps.
This proves `twistedChartModelUnits_natural` and gives
`ordinaryChartModelUnits_natural` by using the identity twist and identifying
its algebra with the ordinary commutant.

The same tensor comparison sends the ordinary chart value of a point after
scalar extension to the extension chart value of that point. On the extension
chart, Frobenius acts on the extension coefficient in each factor, so its
degree-th power is the identity.
