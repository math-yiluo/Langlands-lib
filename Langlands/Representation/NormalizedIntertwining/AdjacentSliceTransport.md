# Transport of adjacent slice numerators to full parameters

Let \(i\) and \(j\) be distinct blocks and let \(Q\) be a rational family
on the line \(z \mapsto z e_i\), with output parameters permuted by the
exchange of \(i\) and \(j\). `RationalFamily.adjacentSlicePullback`
constructs a full rational family with denominator and compact chart
numerator given by pullback along \(s \mapsto s_i-s_j\). It assumes that in
a neighborhood of some complex parameter this chart numerator agrees,
on compact restrictions of actual sections, with an intertwining map at
each parameter.

At each full parameter \(s\), the construction transports a section to
the slice at \(s_i-s_j\) by preserving its compact restriction. It applies
the slice numerator there and extends the resulting compact restriction to
the permuted output parameter. The resulting linear map has the pulled-back
compact numerator by the chart identity for \(Q\). The pullback preserves
polynomiality, and the denominator stays nonzero at some parameter because
the slice is a section of the difference map.

To prove equivariance, fix a group element and a compact restriction.
Composing the pulled-back compact numerator with right translation on
either side gives two polynomial vector families in the character
parameter. Near the given parameter, injectivity of compact restriction
identifies the transported map with the hypothesized intertwining lift.
The two polynomial families therefore agree there. Scalar analytic
continuation and algebraic dual separation extend their equality to
every complex parameter. Injectivity of compact restriction then gives
equivariance of the transported map everywhere, including at the zeros
of the pulled-back denominator.
