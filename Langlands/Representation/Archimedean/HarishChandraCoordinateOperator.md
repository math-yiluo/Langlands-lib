# The symmetrized conormal operator in smooth coordinates

Let \(G\) be a finite-dimensional real smooth Lie group with model
`I` and `hG : IsHarishChandraClass I`. The polynomial
`harishChandraTransverseCovectorPolynomial I hG` uses the coordinates
of a real Lie algebra basis. Its word lift
`harishChandraSymmetrizedWords` is supported on words of length
\(2(\dim\mathfrak g)!\). Evaluating the lift on the complexified Lie
algebra generators gives `harishChandraSymmetrizedPolynomial`.

`harishChandraCoordinateOperator` substitutes the chart vector fields
of the left regular action for the letters in these words. If the
Euclidean chart parametrization and its inverse are smooth on their
domains, the coefficients are smooth on the chart domain. If `I` is
boundaryless, the coordinate action on a manifold test agrees on the
chart domain with the left enveloping action at the
corresponding group point. The proof writes the enveloping element as
the word sum and applies the chart derivative formula at each step of
the word.

At a chart point \(p\) and a real covector \(\xi\), the principal symbol
is the real polynomial value, viewed in \(\mathbb C\), at the scalars
obtained by applying \(\xi\) to the left regular fields at \(p\).
This follows from the common-length word symbol formula and scalar
evaluation of the polynomial word lift. The fields use the inverse
from the left regular action.
