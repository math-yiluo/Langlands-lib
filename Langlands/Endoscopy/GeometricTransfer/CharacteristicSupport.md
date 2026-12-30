# Characteristic polynomials at a twisted central origin

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.1–2, prescribe support by a condition on the semisimple
part. This module gives explicit continuous equations in the special
case of a rational semisimple origin \(c\) fixed by all geometric
twisted conjugations. `CentralChart` records this hypothesis.

For a matrix representation \(\rho\) of dimension \(n\) set
\[
 P_{\rho,x}(X)=\det\bigl(XI-(\rho(xc^{-1})-I)\bigr).
\]
`characteristic` collects its coefficients for every \(n,\rho\).
`coordinates` uses one representation and the \(n\) coefficients of
degrees strictly below \(n\). These maps are continuous in the rational
point topology for an affine group over a topological field, by
continuity of the matrix entries and the coefficient polynomials.
Translation by \(c^{-1}\) converts twisted conjugacy to ordinary
conjugacy over the algebraic closure. Compatibility of the rational
matrix with scalar extension and injectivity on polynomials give
invariance under geometric conjugacy.

For a connected reductive group in characteristic zero these maps are
Jordan parameters. In the commuting decomposition \(x=us=s\alpha(u)\),
the element \(u\) commutes with \(sc^{-1}\) because \(c\) is fixed.
Writing \(V=\rho(u)\) and \(A=\rho(sc^{-1})\) gives
\[
 VA-I=(A-I)+(V-I)A.
\]
The second summand is nilpotent and commutes with the first.
`charpoly_add` proves invariance under such a perturbation over any
integral domain. For the characteristic matrix \(B\) of the first
summand, \(\det B\) is monic. Cancellation by \(B\) shows that the
perturbation \(N\) commutes with \(\operatorname{adj} B\).
Thus \(N\operatorname{adj} B\) is nilpotent. Evaluating its characteristic
polynomial at \(\det B\) gives
\[
 \det((B-N)\operatorname{adj} B)=(\det B)^n.
\]
Canceling the nonzero determinant of the adjugate proves the identity.

`fiber` identifies the fiber of `characteristic` through \(c\) with
`overSemisimple α {c}`. In fact \(P_{\rho,c}=X^n\), and equality with
this polynomial is equivalent to nilpotence of \(\rho(xc^{-1})-I\)
by Cayley–Hamilton and the nilpotent characteristic polynomial formula.
Every rational element centralizes \(c\).
In characteristic zero `coordinates_fiber` proves the same identity
for the zero fiber of the finite coordinates of a closed embedding
\(\rho\). Monicity recovers the polynomial from the lower coefficients,
and `GeometricKernel.isUnipotentSection_of_isClosedSubgroup` detects
unipotence in this one representation. The fiber statements assume
the structure morphism of the group is affine.
