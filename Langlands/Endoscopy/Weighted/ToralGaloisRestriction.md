# Restriction and chart comparison of toral Galois actions

Let \(a\) be a `ToralGaloisAction` at a toral point \(X\), with prescribed
root action \(\rho\) and Weyl group \(W_S\). The following constructions
use its coset and evaluation properties.

* For a field embedding \(i:L\to K\) and a homomorphism
  \(p:\operatorname{Gal}(K/Q)\to\operatorname{Gal}(L/F)\) intertwining
  the field actions under \(i\), `restrict` gives the action \(a\circ p\)
  at \(i\circ X\). The prescribed action must agree with \(\rho\circ p\).
  The coset condition follows by substitution and the evaluation condition
  follows by applying \(i\) to the original evaluation identity.
* Suppose \(S\subseteq M\) and \(\rho_\tau\sigma_\tau^{-1}\in W_M\)
  on characters. Then `enlarge` keeps the same representation at \(X\)
  and changes the prescribed action to \(\sigma\). Indeed, if
  \(a_\tau=w\rho_\tau\), then \(w\rho_\tau\sigma_\tau^{-1}\) belongs
  to \(W_M\) by inclusion of the Weyl groups.

For a vector in a separable closure, `latticeAction_eq` compares the
representation to the action in any `ToralChart` at that vector with the
same prescribed action and root set. Both give the same evaluation on
each character and both lie in the prescribed Weyl coset. Thus for an
ambient regular vector and invertible ambient Weyl order, `eq_of_evaluate`
identifies the two actions.
