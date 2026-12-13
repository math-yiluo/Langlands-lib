# Satake comparison on similitude charts

`chartSatakeComparison` proves `ChartSatakeComparison` for every chart
datum with finitely many factors and nonempty index set, for either the
unit multiplier or the common multiplier constraint. The comparison is
derived for the similitude group products and scalar constraints in
Kottwitz (1986), §4, pp. 249–250 and Clozel (1990), §6.1, pp. 282–285.

The proof assembles the following calculations in the order of the
comparison.

* `SimilitudeLevelCenter` identifies the intersection of each ambient
  double coset through a chart point with the chart double coset and gives
  chart torus representatives. `SimilitudeChartOrd` expresses the multiplier
  constraint on valuation vectors.
* `SimilitudeChartTorus` gives triviality of the multiplier on the radicals,
  compatibility with torus norm, and the Cartan order comparison on the
  chart. `ord_commonNorm` computes the order of the common scalar norm.
* `SimilitudeChartSpherical` supplies spherical extensions on both sides.
  `isProductNormPair_piTensor` combines factor norm pairs. The chart torus
  Haar measures of `SimilitudeChartTorusHaar` have level volume one.
* For any such extensions, `SimilitudeChartCoefficients` gives equality of
  the coefficients on chart tori and vanishing outside the allowed order
  lattices. `isChartNormPair_iff` then identifies the two norm-pair tests
  by the normalized torus integrals.
* Finally `eq_zero_of_not_scalarNormCondition` applies the character twist
  argument of `SimilitudeChartNormVanishing` with `productSatakeInjectivity`.
  A multiplier outside the scalar norm condition is detected by a character
  trivial on the norm lattice. Equality of Satake transforms forces the
  base extension to agree with its twist, so its value there vanishes.
