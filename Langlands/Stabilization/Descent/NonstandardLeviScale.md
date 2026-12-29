# Dilation and the proper Levi terms

`NonstandardLeviScaleStatement` gives the triangular step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.7 (2), (4)–(6), pp. 700–703, in coordinates on unipotent
orbits. Write \(b=q^{-1}\), where \(q\) is a nonzero rational number
which is a unit outside the finite set \(V\) containing the infinite
places. The test on the Lie algebra changes from \(f\) to
\(Y\mapsto f(bY)\).

## Paired expansions

`Scale.Expansion` uses the triangular arrangement of the weighted
integrals in `Geometric.UnipotentReturnStatement`. Each lower interval
of Levi indices is finite. At each index \(G\) there is a pinned group,
local pins, ordinary truncation data, a nonzero Weyl order \(W_G\), a
finite family of orbit labels \(U_G\), coefficients \(a_G\) and a
permutation \(p_G\) of the labels. The intended permutation sends the
orbit argument to its multiple by \(b\) and transports the measure.
The original diagonal orbit rows \(J_G^G\) are linearly independent as
functions of the test index. Tests at different indices may vary
independently.

`Expansion.Compatible` requires the following inputs at each \(G\).

* The sums
  \[
  \sum_{M\le G}\frac{W_M}{W_G}\sum_{x\in U_M} a_M(x)R_M^G(x,t)
  \]
  for \(R=J,K\) give the ordinary and dilated unipotent terms,
  respectively. `Scale.continued` takes the chamber polynomial of the
  integrated kernel for the coarse class of one and evaluates it at the
  distinguished parameter. Both adelic tests have common Lie coordinates
  for each parabolic kernel as in `Parabolic.Unfolds`.
* For every \(M\le G\) the two rows \(J_M^G(p_M x,t)\) and
  \(K_M^G(x,t)\) have the common perturbation limits of
  `Perturbation.Limits`. The first orbit argument is multiplied by
  \(q\) to reach the second. This explains the direction of \(p_M\).

The conclusions are the comparison of these two rows, the identities
\(a_M(p_M x)=a_M(x)\), and equality of the two sums over \(x\) for
each \(M\le G\) separately. The ambient block gives (2) when identified
with the invariant unipotent distribution. The hypotheses retain the
geometric expansions, their interpretation in orbit coordinates,
independence, the unfoldings and the common perturbation formulas. In
particular the statement does not construct the required measures or
prove analytic continuation.
