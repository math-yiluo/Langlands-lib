# Positivity of stable orbital integrals of unit tests

The last argument of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.7, printed p. 1240, following (1),
uses nonnegativity of the outside unit factors. The chosen unramified
point gives a strictly positive contribution. The condition at places
outside the level is stated in X.3.5, p. 1165.

This is the local assertion at a finite place. We allow any compact
open subset \(K\) of the twisted chart, in particular a hyperspecial
coset. The test is its characteristic function with value one on \(K\).
Let \(p\) be strongly regular and use a `Weighted.StableSource` with
trivial character. Then
\[
 I(p,1_K)=|D(p)|^{1/2}
 \operatorname{vol}\{G_p(F)x:x^{-1}p\theta(x)\in K\}.
\]
Here \(G_p\) denotes the neutral centralizer. The quotient measure is
the one compatible with the specified ambient and neutral Haar measures.
The discriminant is the absolute value of the moving determinant of the
twisted adjoint action. `mass` is the real number on the right hand side.
It is nonnegative and is positive exactly when the rational orbit meets
\(K\).

In the stable coordinates of `Weighted.SourceStabilityLaws`,
\[
 SI(p,1_K)=\sum_{r\in\mathcal R(p)} I(r,1_K),
\]
where \(\mathcal R(p)\) contains one representative of each rational
orbit in the stable class. No further component index is inserted
in this sum. Its real value `stableMass` is positive exactly when that
class meets \(K\), in particular if \(p\in K\). This calculation is
local and does not require an assertion about convergence of a product
of orbital integrals over the places of a number field.
