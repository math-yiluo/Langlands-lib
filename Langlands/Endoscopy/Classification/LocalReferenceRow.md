# Reference tests under the orthogonal index correction

The comparison for AGIKMS §5.4 (pp. 102–103) uses the two character
identities on one packet with ordered endoscopic factors. `LocalIndex`
relates matching in subgroup coordinates to the convention for packet
rows, including the split orthogonal group of dimension zero. This module
transports the reference charts and product tests of `LocalReferenceImage`
and `LocalReferenceProducts` through that change of coordinates.

## Matching and orbital readings

Write \(c_H\) for `correction H`, equal to two at the split zero-dimensional
orthogonal group and one otherwise. For a principal chart at a factor key,
`Side.PrincipalChart.onRow` multiplies the connected test by \(c_H\).
The inverse correction in the principal matching predicate of `Transfers.row`
cancels it. The general linear test is unchanged. If the ordered orbit
weights are multiplied by \(z\), the stable reading is multiplied by
\(z c_H\). `LocalGroup.scaleOrbits` retains each representative and each
quotient measure, changing only the coefficient of the orbital integral.

For a source \(G\) and ordered factors \(H_+,H_-\), the tensor multiplier is
\[
  \rho = \frac{c_G}{c_{H_+}c_{H_-}} .
\]
`Transfers.ReferenceChart.rowChart` puts \(\rho\) on the positive orbit
weights and one on the negative weights. `rowTarget` evaluates the two
tensor distributions on pure tensors and uses compatibility of scalar
multiplication with transport to the key. The result agrees with applying
`Transfers.splitChart` to the tests. Hence `splitChart_matches` gives the
ordered matching equivalence. The full source, ambient diagram, selected
regular rows and source range remain unchanged.

## Equality of product classes

The two principal readings have been multiplied by \(\rho c_{H_+}\)
and \(c_{H_-}\), respectively. Both scalars are nonzero. Each projected
factor space is a complex submodule, so multiplying the witnessing classes
by the corresponding scalars or their inverses proves `row_products` in
both directions. Intersecting with the unchanged ambient projection
gives `row_classes`.

`row_productTests` preserves the ambient linear map and its range in both
cases of the product criterion. In the exchange case it also preserves the
automorphism, the swap identity and all diagonal tests.
`LocalSystem.OverlapProducts.row` applies this at every overlap key.
These transport results concern the matching coordinates. Interpreting
the corrected packet values via the actual subgroup index still uses the
`TrivialEndpoint` hypothesis of `localIndex`.
