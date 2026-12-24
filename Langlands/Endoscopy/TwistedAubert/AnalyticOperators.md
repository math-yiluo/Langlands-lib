# Analytic specialization from punctured identities

This criterion for comparing twisted factors is motivated by the fixed-cell
calculation in AGIKMS §4.3, pp. 84–86. It uses one complex parameter and
fixed algebraic vector spaces.

`AnalyticOperator` asks that each constant vector be mapped to a finite
analytic section. Linearity and multiplication by analytic scalars show that
the family then acts on all finite analytic sections, hence on their germs.
The resulting linear map `push` commutes with multiplication by the
coordinate. Its specialization is the original operator at zero.

In an `AnalyticComparison` the two families compose to multiplication by
$z^d$ in each order on a punctured neighborhood of zero. By the punctured
equality criterion for germs this yields the two exact identities on the
section spaces. The same argument lifts a pair of operators at zero whenever
they extend to analytic families intertwined by the forward map on a
punctured neighborhood. These extensions can be chosen separately for each
group element and for the twist. Under these hypotheses
`AnalyticComparison.common` uses the parameter filtration to prove that the
two specialized representations have common twisted factors.
