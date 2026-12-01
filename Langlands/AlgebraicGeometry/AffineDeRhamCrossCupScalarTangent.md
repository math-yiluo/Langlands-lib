# Tangent evaluation of cross cup cochains through a dual-number point

Let \(X\) and \(Y\) be schemes over \(R\), with product \(P=X\times_R Y\) and
product cover built from covers \(U\) of \(X\) and \(V\) of \(Y\). Let \(k\) be a
field over \(R\), and let \(a\colon Z[\varepsilon]\to P\) be a morphism over the
base from the thickening of a \(k\)-scheme \(Z\). Assume:

- its first component is the projection \(Z[\varepsilon]\to Z\) followed by a map
  \(b\colon Z\to X\);
- its second component is the structure map followed by a dual-number point
  \(c\colon\operatorname{Spec}k[\varepsilon]\to Y\) over the base.

Fix a cover \(U'\) of \(Z\) and chart maps into the product cover and into the
scalar extension of \(U\).

- `pointFormValue`: the \(\varepsilon\)-evaluation at \(c\) of the component of a
  degree-zero one-form cochain on the chart of a one-tuple \(\tau_0\) whose
  preimage under \(c\) is everything. This value is an element of \(k\).
- `pointFormValue_eq`: on a Čech-closed degree-zero cochain, that is, a
  compatible family of closed forms, the value does not depend on the chart.
- `reducedFunctionPullback`: the pullback of a degree-one function cochain on
  \(U\) to \(U'\), through the scalar pullback to \(X_k\) and the chart
  assignment.
- `scalarTangentCochainEvaluation_cupOne_closedForm`: let \(x\) be a degree-one
  de Rham cocycle on \(U\) and \(\omega\) a compatible family of closed forms on
  \(V\), viewed as the cocycle \((0,\omega)\). The tangent evaluation of the
  degree-one form component of their cross cup cochain (`cupOneCochain` of the
  pullbacks to the product) is the reduced function cochain of \(x\) multiplied
  by `pointFormValue` of \(\omega\).
- `scalarTangentCochainEvaluation_cupOne_closedForm_fst`: if instead the first
  factor is a family of closed forms \((0,\omega)\) on \(U\) and the second is
  any cocycle, the evaluation vanishes.

## Proofs

The form component of the cup cochain on an edge is the function part of the first
factor times the pulled-back form of the second, plus the pulled-back form of
the first times the function part of the second. The pullback along \(a\) of a
form from \(X\) factors through the projection of the thickening, so its
evaluation vanishes (`scalarTangentEvaluation_pulled_of_projection`). A form
from \(Y\) is evaluated at the point \(c\)
(`scalarTangentEvaluation_pulled_of_structureMap`). The constant coefficient of
a pulled-back function from \(X\) is its reduced pullback
(`tangentSectionMap_scalar_pulled_fst`). In the second statement the function
part of the first factor is zero, so only terms with vanishing evaluation remain.
