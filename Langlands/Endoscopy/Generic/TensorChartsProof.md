# Matching on a product chart

`tensorCharts` proves `TensorChartsStatement`. Given the neighborhoods
$U,V,W$ from `FactorNeighborhoods`, keep $U$ on the source and use

\[
  (V\cap \operatorname{target}(a)) \times
  (W\cap \operatorname{target}(b))
\]

on the product. Both chart targets are open and contain the identity.
Fix a common scale $t$ and tests satisfying the support conditions and
the product group equations of `OrbitalNeighborhoods`.

## Decomposing the target test

Transport the group test $g$ by the inverse product chart using
`GermDilation.transport`, obtaining a Lie algebra test $\phi$.
The lemma `localTensors` expands $g$ as a finite sum of tensors and cuts
each factor down to the corresponding projection of the support of $g$.
These projections are compact and open, hence clopen in the Hausdorff
factors. The cutoffs preserve the sum on the product of the projections,
and both sides vanish outside it. Each factor is now supported in its
prescribed neighborhood and chart target.

Transporting these factors individually yields simultaneous expansions

\[
 g = \sum_i u_i\otimes v_i, \qquad \phi = \sum_i y_i\otimes z_i.
\]

The second equality follows from the first in the chart and from zero
extension elsewhere. `flipChart` expresses the resulting relations in
the direction from Lie algebra to group.

## Pairing the class systems

Take any source and factor class systems satisfying the chart conditions
at a given row. The bijection in `TensorRow` writes each product term as
a pair of factor terms. `pairedClass` uses the pair of group representatives
and the product of the weights. The componentwise action gives the required
stabilizer condition. The two chart membership equivalences combine by
conjunction, and the weight law follows from `TensorTerm` and the power
law for $r+s$. Thus the given product group equation applies to this system.

## Evaluating the group equation

Write $R(t)$ for `dilationRadius t`. For a row $A$ with class system $p$
satisfying `InChartAt` with exponent $r$, `groupOnChart` gives

\[
 A.\mathrm{groupValue}(p,u) = R(t)^r A.\mathrm{value}(x\mapsto y(t^2 x))
\]

when $y$ and $u$ correspond in the chart. On each stabilizer quotient,
the two integrands agree on representatives by the chart identity and
vanish together off the chart. The factor $R(t)^r$ comes from the weights.

Apply this formula to the product row with exponent $r+s$. The square
dilation acts on both factors of each tensor in the expansion of $\phi$.
The assumed equality of the product row distribution with the tensor of
the factor distributions and `Distribution.tensor_apply_tensor` split
each term. Since $R(t)^{r+s}=R(t)^r R(t)^s$, applying `groupOnChart` to
each factor gives the sum of products of group values required by
`FactorNeighborhoods`. Its matching conclusion applies to the original
tests by the expansion of $g$.
