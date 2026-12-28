# Finite-place heights modulo the fixed split centre

Let \(M\) be a pointed twisted source over a nonarchimedean local field of
characteristic zero, with twisting automorphism \(\alpha\). Write \(H\)
for the logarithmic height on rational points, evaluated on the rational
characters fixed by \(\alpha\). Its target here is the realized image
\(\Lambda\).

`CentreHeights.Statement` asserts that \(\Lambda\) is finitely generated
over \(\mathbb Z\) and that a largest split subtorus of the fixed centre
exists. For every choice \(i:A\to M\) of this subtorus there is a finite
set \(S\subset\Lambda\) such that each \(y\in\Lambda\) can be written
\[
  y=H(i(a))+r,\qquad a\in A(F),\quad r\in S.
\]
This is precisely `EpsilonLift.FiniteHeights` for that choice.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, p. 1228 and X.7.3, p. 1233, proof of (8), use the split
component at a contributing place to control the central characters.
The assertion here is a derived local ingredient for lifting an almost
compact class one height at a time. It allows the choice of sections on
finitely many initial heights. Finiteness of the contributing spectral
parameters is a separate issue.
