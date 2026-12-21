# Restricting the common denominator to a line

`pointIntegralBridge` proves `PointIntegralBridgeStatement`. The construction
uses the Library proof `conditionalParabolicIntertwining` of the point-group
version of Waldspurger, IV.1.1. In particular this supplies both full domain
and rationality for the **same** compact operator on the saturated cone.

Let $R$ be its cone threshold and let $c>0$ be the constant in the root
bound of `PointPresentation`. For $\Re s>\max(0,R/c)$ every required root
pairing exceeds $R$. Thus $\chi_s$ lies in the cone, hence in its saturation.
The one regular denominator $b$ from rationality is nonzero at every such
$\chi_s$. The function $d(s)=b(\chi_s)$ is entire by `PointIntegral.regular`,
which uses algebra generation by character evaluations and the exponential
formula on the line.

For each compact input separately, expand the cleared operator as a finite
sum of fixed vectors times regular functions. Evaluating the sum along the
line defines a weakly entire vector function on the whole plane. Additivity
and homogeneity hold on the half-plane because the cleared operator there is
linear. `PointIntegral.extend` applies the identity principle after every
algebraic linear form, then uses separation by the dual. This proves the two
laws everywhere, giving the global linear numerator in `numerator`.

In `restrictLine` the map on compact inputs is defined by lifting at zero,
restricting the section, then taking the point-group compact picture. At any
other parameter the same map works by equality of compact evaluations under
chart change and by `PointRestriction.compact`. Compose the compact numerator
with this fixed input map and with evaluation at the identity followed by the
value equivalence. On the half-plane `standardCompactOperator_spec` identifies
the resulting value divided by $d$ with the point-group weak integral. For
each smooth test on the original value space, `transfer` takes its matching
test on the point group, uses the integrand equality on quotient representatives,
and pulls back integrability and the scalar integral along the given
measure-preserving map. This yields exactly the original same-Levi weak
integral at the identity, without using a connected-group lift of the Weyl
representative.
