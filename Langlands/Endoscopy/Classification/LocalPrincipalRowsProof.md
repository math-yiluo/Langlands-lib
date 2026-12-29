# Measured Levi rows from adapted ambient rows

`PrincipalCuts.measuredRows` proves [`MeasuredRowsStatement`](LocalPrincipalRows.md)
using `SimultaneousTransfer.Bifactor.leviBifactor`. The construction
uses the pointwise geometric and measure assumptions in `Row.Adapted`.

For an ambient representative \(X=j(m)\), equivariance of \(j\) and its
injectivity identify the Levi centralizer with the inverse image of the
ambient centralizer. This proves closedness. Containment of the ambient
centralizer in the image of \(i\) gives surjectivity of the restricted map.
The inclusion is a topological embedding by restricting the chart product
to the unipotent identity. Thus the centralizer isomorphism and its inverse
are continuous.

`restrict_measure` transports the ambient subgroup Haar measure by the
inverse isomorphism. Right invariance is preserved, so
`QuotientIntegration.compatibleMeasureExists` gives the quotient measure.
Properness of the Levi orbit map gives integrability by `weightedIntegrable`.
For a supplied Jacobian \(a\), the Levi multiplier is
\(d_G/(r(m)a)\). Positivity of both factors makes this well defined and
gives exactly the normalization in `Descent.Extends`.

`listOfLifts` chooses one lift of each member of a finite set and constructs
a bijection from the resulting image back to that set. On each side of an
adapted row, equal lifts would have equal ambient points, so pointwise
injectivity supplies the required uniqueness. The target stays nonempty.
The source factors are copied along its bijection \(e\). Reindexing the Levi
root and pairing data along \(e\) allows the relative factor comparison to
be applied to the graph of \(e\). This gives the ratio law for the copied
factors. If the source is nonempty, any entry supplies the required base
value. The construction also works for an empty source.
