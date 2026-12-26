# Projected height of a stable orbital evaluation

This supplies the geometric step in the compactness argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.2, pp. 972–973. The height relevant for auxiliary
tests in VIII.2.2, p. 958, is the height on the group downstairs.

Let \(Y\) be a nonarchimedean `StableSpace` in characteristic zero.
Write \(\pi:J(F)\to H(F)\) for the auxiliary projection. With the
chosen rational origin, use the logarithmic height \(H_\theta\)
computed on the rational characters fixed by the twist of \(H\).
For a regular point \(p\) upstairs put
\[
 h(p)=H_\theta(\pi p),\qquad
 O_p=\{y\in H(F)\mid H_\theta(y)=h(p)\}.
\]

`TwistedStableHeightStatement` has three conclusions.

* Geometrically twisted-conjugate rational points downstairs have
  equal height.
* The stable orbital evaluation at \(p\), using the given representatives,
  discriminant and quotient measures, is a stable geometric distribution.
  It vanishes on every character test zero over \(O_p\).
* For every compact \(\Omega\subset H(F)\) there is a finite set of
  heights \(E\) such that \(O_p\) is disjoint from the twisted rational
  conjugacy saturation of \(\Omega\) whenever \(h(p)\notin E\).

In the second assertion geometricity requires support on finitely
many rational orbits. The larger set \(O_p\) serves as a common
carrying set for estimates, and need not itself have finitely many
orbits.
