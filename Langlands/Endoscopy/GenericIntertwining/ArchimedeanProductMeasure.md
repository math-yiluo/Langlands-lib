# Product measures under length-additive charts

For a chart `p : Product a b c`, `Product.chart_translate` describes
right translation by an element \(n\) of the target radical. Write
\(y'=yn\) in the quotient for \(b\), and let \(v\) be the chosen
section. Then \(q=b^{-1}v(y)n v(y')^{-1}b\) belongs to the intermediate
radical. The translated value of the chart at \((x,y)\) equals its value
at \((xq,y')\). The proof uses the two section identities and the fact
that the right Levi discrepancy in the composite representative normalizes
the source radical.

`Product.map_prod_right` deduces that a measurable chart pushes the
product of right invariant s-finite measures to a right invariant measure.
Apply Tonelli to the preimage of a measurable set, integrating in \(x\)
first. Right invariance in \(x\) allows the change of variables by \(q\)
for each fixed \(y\). Right invariance in \(y\) handles the outer integral.
This argument needs no measurable choice of the fiber translations.

For a length-additive pair with opposite representatives, the chart
from `ArchimedeanProductEquiv` is a homeomorphism `productHomeomorph`.
Continuity follows from `complementHomeomorph` and group multiplication.
For the inverse, recover the combined representative continuously by
the complement at \(c\), then project to the quotient at \(b\) to
recover \(y\). Remove \(v(y)\) on the right, conjugate back by \(b\)
and project to recover \(x\).

When the two factors and a third right invariant measure on the target
are nonzero and finite on compact sets, `measurePreserving_smul` compares
the pushforward to the third measure. The homeomorphism preserves
finiteness on compact sets, so `measure_eq_smul` gives a positive
proportionality factor. Its value depends on the three normalizations.
