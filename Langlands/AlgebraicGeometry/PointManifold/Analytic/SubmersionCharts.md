# Submersion charts on complex points

Let \(\rho:Y\to S\) be smooth of relative dimension \(r\), with \(S\) smooth
of relative dimension \(m\) over \(\mathbb C\). Fix a point chart \(c_S\) on
the complex points of \(S\). At each complex point \(y\) above the chart
source, `exists_submersionChart` constructs a regular chart of \(Y\) with
values in \(\mathbb C^m\times\mathbb C^r\). On its source, the first
coordinate is \(c_S\circ\rho(\mathbb C)\), and its image under
\(\rho(\mathbb C)\) lies in the source of \(c_S\).

The proof uses the standard smooth local description of a smooth morphism
and the complex inverse function theorem.

1. Choose a standard smooth affine neighbourhood of \(y\) over an affine
   open of \(S\). The algebra presentation gives an étale map from a
   polynomial algebra in \(r\) variables over the base ring to the
   coordinate ring of the neighbourhood. Take a smooth affine point
   chart of dimension \(m+r\) on this neighbourhood.
2. In that chart, form the map whose coordinates are the base chart
   coordinates and the values of the \(r\) polynomial variables. Regularity
   of inverse chart families gives \(C^2\) differentiability of both groups
   of coordinates. `PointChart.localValue_ofCoord` identifies evaluation of
   an affine section with evaluation in the inverse chart.
3. If a tangent lies in the kernel of the derivative, it annihilates the
   evaluations of the polynomial variables. Each base section evaluates
   locally as a function of the base chart coordinates, so the same tangent
   also annihilates the base ring. Induction on polynomials and the
   derivation rule show that it annihilates the polynomial algebra.
   Formal unramifiedness gives vanishing on the whole coordinate ring by
   `fderiv_eq_zero_of_formallyUnramified`. The separation of tangents by
   coordinate ring evaluations in the affine chart then gives a zero tangent.
4. The source and target of the derivative both have dimension \(m+r\).
   The derivative is therefore invertible. Composing the original chart
   with the local inverse function theorem's open partial homeomorphism
   gives the required regular chart.

The regularity and inverse function lemmas are in
[`RegularPointCharts`](RegularPointCharts.md).
