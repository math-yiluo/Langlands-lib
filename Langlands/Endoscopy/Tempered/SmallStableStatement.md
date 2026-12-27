# Uniform chart coverage for regular stable classes near zero

`Langlands.Endoscopy.Tempered.SmallStableStatement` is a local geometric lemma for passing from group orbital sums to Lie algebra orbital sums in the character expansion used in AGIKMS, Appendix D.4, pp. 188–189. It isolates the need for a single chart to meet every rational orbit in the stable class. This is a derived statement.

Let $G$ be a connected reductive affine group locally of finite type over a nonarchimedean local field $F$ of characteristic zero. Write $\mathfrak g$ for its rational Lie algebra. The assertion has three parts.

* For any matrix representation $\rho$ of dimension $n$ with injective differential over $F$, and any neighborhood $U$ of $0$ in $\mathfrak g$, there is a neighborhood of zero in $F^n$ with the following property. If $X$ is regular and the coefficients of degrees $0,\ldots,n-1$ of the characteristic polynomial of $d\rho(X)$ belong as a tuple to this neighborhood, then some rational conjugate of $X$ belongs to $U$.
* Given $U$ as above, for all sufficiently small $X$, every regular rational $Y$ conjugate to $X$ over a field extension $K/F$ has a rational conjugate in $U$. The neighborhood of $X=0$ is independent of $K$.
* Let $e$ be an open partial homeomorphism from $\mathfrak g$ to $G(F)$, defined at zero and satisfying `IsLieExponential` on its source. For sufficiently small $X$, assume that all rational Lie algebra points conjugate to $X$ over a separable closure are regular. Every rational group element geometrically conjugate to $e(X)$ then has a rational conjugate in the target of $e$.

Here regularity is `LieKernel.Regular`, and the conjugations are by elements of $G(F)$ whenever rational conjugates are asserted. The last part controls the representatives required for applying a chart to a stable orbital sum.
