# Countable derivative coordinates on uniform-growth spaces

The declarations lie in `Langlands.Covering.CentralCover`. For each function \(f\) in
`UniformGrowthFrechetSpace`, `weightedDerivativeOperator` is the complex linear map
that sends an enveloping-algebra element \(a\) to the bounded weighted derivative
of \(f\) along \(a\). The weight is fixed across all operators.

For a covering map and a family \(a : I \to U\) in the archimedean enveloping algebra,
`UniformGrowthFrechetSpace.selectedDerivativeCoordinates` collects the weighted
derivatives along the \(a(i)\) as a continuous linear map to
\(\prod_{i\in I}\ell^\infty(E)\).

For a finite central covering, a finite-level subgroup, and a family spanning \(U\)
over \(\mathbb C\), `isClosedEmbedding_selectedDerivativeCoordinates` proves this is
a closed embedding. By span induction, each full coordinate can be recovered by
a continuous linear map in the selected coordinates. The product of these maps is
a continuous linear reconstruction \(Q\). Composing the selected coordinate map with
\(Q\) gives the full coordinate map, which induces the topology by
`isInducing_derivativeCoordinates`. Its coordinate at the unit operator detects
equality. A tuple \(y\) lies in the selected range exactly when \(Qy\) is in the full
range and restriction of \(Qy\) to the selected coordinates gives \(y\).
The full range is closed by `isClosed_range_derivativeCoordinates`, and the latter
condition is a closed equalizer in the product of Banach spaces.

`isCompletelyMetrizableSpace_of_countable_span` then gives complete metrizability for
a countable spanning family, using complete metrizability of countable products of
Banach spaces and their closed subspaces.
