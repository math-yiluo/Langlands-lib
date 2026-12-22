# The exceptional Whittaker equation for the paired table operator

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem 1.8.1(1), p. 27, compares a normalized intertwiner in the negative determinant case with left translation by the ambient involution. For the full orthogonal group the Whittaker space of an induction can have dimension two. The trace argument in Appendix D.2, pp. 181–182, calls for control of the action for every inducing class, including that possibility.

`SignedOuterNormalizationStatement` gives the normalization clause of `TablePlace.OuterData` for the signed presentations under explicit local hypotheses. Write $S$ for the table self-map and $\rho$ for the table induction. For every class and every Whittaker functional $\ell$, the conclusion is

$$\ell(S\rho(\delta)y)=\ell(y).$$

Here $\delta$ lies outside the identity subgroup $H$, squares to one and preserves the Whittaker datum on $U\le H$. It differs in role from $\epsilon_0$, an element in the residual group used to change the Levi lift. The finite dimension bound for a class is two if the parabolic is contained in $H$ and one otherwise. The statement requires no analytic realization on a class with zero Whittaker space.

The hypotheses on the signed lifts, the product character identity, lower-degree residual ECR2, the generic residual pairing and normalized general linear block lines are those of `SignedLeviWhittakerStatement`. Repeated occurrence labels have the same pairing. They are used to identify the shifted operator on the inducing functional. The degree tests are retained on both the residual and the general linear hypotheses.

For each class with nonzero Whittaker space, one assumes a generic realization, a lift shifted on the left by $(1,\epsilon_0)$ and a nonzero inducing Whittaker functional $\omega$. `OuterEquationData` requires that lift to lie outside $H$ and imposes the exceptional equation on the **unpaired** normalized operator computed with the original family and scalar. Its two functionals are continued Jacquet integrals for $\omega$, on cells related by conjugation by $\delta$ with matching measures. The smoothness, closedness and open embedding conditions enable the open cell test. Identification of such data and the per-class dimension bound are separate inputs.

This derived assertion uses the change of representative to realize $S$ and the open cell test to compare the resulting functionals. In the two-dimensional case the translated section gives a second test and the two crossed evaluations vanish. Thus no assumption on the scalar of the paired self-map is required. The assertion supplies one clause of the outer argument and leaves the packet and dimension count hypotheses of that argument separate.
