# Transformation laws of the real modified integral

`ElementLawsStatement` isolates the linearity, change of measures, change of
representative and vanishing needed to descend the elementwise formula of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2 and II.1.5, to the pairing of V.1.3, p. 474.

Fix the real group and Levi charts and the root and Haar coordinates in
`RealJData`. Write \(J(p,dg,dh,f)\) for `weightedJ` at a fixed character
\(\omega\) on the ambient real group. The hypotheses are as follows.

* `ModifiedConvergence` requires, for every point, pair of Haar measures and
  compact smooth test, eventual absolute integrability of the densities of
  every Levi term and convergence of the modified sum through regular
  logarithms to `weightedJ`.
* The vector system `RealCorrection.modified` is the same at \(p\) and
  \(y^{-1}p\tau(y)\) for every real Levi element \(y\). This compares the
  outputs of the rank-one coordinate choices before forming chamber products.

Under these hypotheses the conclusion `ElementLaws` consists of four assertions.

1. The function of \(f\) is complex linear.
2. Changing measures to \(dg',dh'\) multiplies the integral by
   \(c(dg',dg)/c(dh',dh)\), where \(c\) is `Measure.haarScalarFactor`.
3. Conjugating \(p\) by \(y\) and transporting \(dh\) by the given continuous
   group isomorphism \(z\mapsto y^{-1}zy\) multiplies the integral by
   \(\omega(j(y))^{-1}\). The Haar coordinate \(dh\) is on the real points of
   the neutral algebraic centralizer inside the Levi.
4. If \(\omega\circ j\) is nontrivial on the **full** real twisted centralizer
   in the Levi, the value is zero. This is the convention of the remark in
   II.1.2, p. 186, including the case when the character kills the neutral
   centralizer.

The implication is independent of unitarity of the character. It does not
assert the analytic hypotheses or the class invariance of the root data.
