# Compact chart estimates for real perturbation limits

`perturbationContinuity` proves `PerturbationContinuityStatement`. It gives
the distribution estimate relevant to Mœglin–Waldspurger V.1.3, p. 474,
conditional on convergence and eventual integrability. It applies to both
families in `OrbitalIntegral`.

## An estimate at each perturbation

Fix a compact set \(K\) of real points. Choose a smooth compactly supported
function \(b\) equal to one on \(K\). Eventually the Levi densities
\(d_L\) for this one test are integrable. At any such perturbation let
\(F\) be the map from the common quotient to the perturbed orbit. It is
continuous by descent through the open quotient map. For any \(f\) supported
in \(K\), its density is \(d_L(q) f(F(q))\). This identity also holds in
the case where the character convention sets both densities to zero.

Write \(c_L\) for the product of the Levi correction with the square root
of the discriminant. The linear form
\[
 T(f)=\sum_L c_L\int d_L(q)f(F(q))\,d\nu(q)
\]
is defined on all compact tests since these tests are bounded. It agrees
with the perturbation sum on tests supported in \(K\), and satisfies
\[
 |T(f)|\le \left(\sum_L |c_L|\int |d_L(q)|\,d\nu(q)\right)\sup |f|.
\]
The constant can depend on the perturbation.

## Passing to the limit

Taking a common compact set for the tests in an addition or scalar
multiplication identity proves linearity of the limit. For a compact chart
support, take \(K\) to be its image under the inverse chart. Choose a
sequence tending along the regular filter, which is countably generated and
nontrivial by density off the restricted root walls. Discard enough initial
terms for the preceding construction to apply. Composing each linear form
with extension by zero from the chart gives a continuous linear form on
the fixed-support smooth tests, by the zeroth seminorm bound.

For each chart test the resulting sequence converges, so its range is
bounded. The fixed-support test space is Baire, and Banach–Steinhaus gives
equicontinuity and hence continuity of the limit there. A continuous
seminorm bound supplies finitely many derivative orders. Restriction to
chart coordinates followed by extension by zero recovers the original
supported test, giving the required estimate by the sum of derivative
suprema up to the largest of those orders. Finally the continuous chart
maps of a distribution imply continuity for `testTopology` by its defining
property. This argument does not give an order-zero estimate for the limit.
