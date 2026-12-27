# Scalar integrals for real smooth tests

`CompactTransfer.SmoothMatrixStatement` concerns one twisted inducing block, a character $\beta$, and fixed irreducible compact models as in `OrdinaryMatrix`. It gives a scalar criterion for the matrix realization used in Delorme–Mezo, *A twisted invariant Paley–Wiener theorem for real reductive groups*, §8.5 (8.6)–(8.7), pp. 373–374. This is a step towards the compact type bound of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (2), p. 461.

Take the smooth compactly supported tests in twisted charts on a real reductive group. The test space is stable under left compact translations and all twisted right translations (`Tests.LeftCompactRightGroupStable`). Fix a Haar measure. Write $j_x$ and $i_x$ for the input and output maps at parameter $x$, with $i_x$ an isometry onto the entire selected isotypic space. Then for each test $f$ of this single left type there is a unique matrix family $F$ satisfying `Frames.Integrates`, namely integrability and the identity

$$\int f(g\delta)\pi_x(g)j_x(v)\,dg = i_x(F(x)v)$$

for all $x,v$. All integrals use the pullback of Haar measure to the top subgroup.

`Frames.scalarIntegral` is the function of $x$ given by

$$\int f(g\delta)\ell(i_x^*\pi_x(g)j_x(v))\,dg.$$

Varying $f$ of this left type, the vector $v$ and the linear functional $\ell$ gives a span `integralSpan` equal to `entries`, the span of matrix entries from realized families. Thus containment of all required functions `IsCoefficient` in this scalar integral span implies `HasMatrixType`. The containment itself remains a separate hypothesis about the ordinary representations.
