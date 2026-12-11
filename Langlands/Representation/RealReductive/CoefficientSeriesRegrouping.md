# Grouping polynomial-exponential terms of equal weight

`CoefficientExpansion.ofFiniteFibers` takes polynomials of uniformly bounded
degree indexed by a family of normalized weights. At each weight it sums the
polynomials over the corresponding finite fiber. This preserves the degree bound
and confines the support to the range of the weight map.

Evaluation in the fixed split basis commutes with the finite polynomial sum.
The normalized exponential is constant on a weight fiber. Consequently the
resulting term equals the sum of the corresponding original terms.
`hasSum_ofFiniteFibers` obtains the same total by summing over weights.
The triangle inequality bounds each grouped term by the sum of norms on its
fiber. Summing these bounds proves absolute summability of the grouped series.
