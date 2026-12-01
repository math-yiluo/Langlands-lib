# Refinement and the scalar tangent evaluation

This module continues `AffineCechDeRhamScalarTangent`, with the same setting.
\(a\colon X[\varepsilon]\to Y\) is a morphism over the base from the dual-number
thickening of a \(k\)-scheme to an \(R\)-scheme.

- `epsilonEvaluation_mapOneAcross_mapOne`: consider an algebra map on the source
  ring that is compatible with two dual-number points. The
  \(\varepsilon\)-evaluation of the scalar pullback of a form is unchanged by
  it. This is a ring-level transport statement used to compare evaluations on
  different charts.
- `scalarTangentCochainEvaluation_refine`: let \(V_1\) be a refinement of a cover
  \(W\) of \(Y\) with chart map \(\rho\), and let \(\alpha_1\) assign charts of
  \(V_1\) to the charts of a cover \(U'\) of \(X\). The scalar tangent
  evaluation of a refined one-form cochain with \(\alpha_1\) is the evaluation
  of the original cochain with the composite assignment \(\rho\circ\alpha_1\).
- `scalarTangentOverlapClass_of_refinesToFirstChern`: let \(z\) be a degree-two de
  Rham cocycle on \(W\) with zero function part. Suppose that, refined to
  \(V_1\), its class is the first Chern class of a line bundle \(L\) trivialized
  on \(V_1\) (as in `RefinesToFirstChern`). Then the class of its scalar
  tangent cocycle, computed with the chart map \(\rho\circ\alpha_1\), is the
  class of the normalized transitions of \(a^*L\) on \(U'\).

## Proof of the last statement

By `scalarTangentCochainEvaluation_refine`, the evaluation of \(z\) with
\(\rho\circ\alpha_1\) is the evaluation of its refinement with \(\alpha_1\). The
refined class equals the first Chern class, so
`scalarTangentOverlapClass_eq_of_degreeTwo_class_eq` on \(V_1\) replaces the
refined cocycle by `firstChernCocycle`, and `scalarTangentOverlapCocycle_firstChern`
computes the result. The refined degree-two cocycle is a cocycle by
`refinementTwoCochain_cycle`.
