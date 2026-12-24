# Diagonals on all standard weight spaces of a unitary Levi

Let $D/F$ in the common closure represent a p-adic quadratic extension $E/F$. Take a tempered Levi parameter in the sense of `QuasiSplitUnitary.IsTemperedLeviParameter` for a full general linear correspondence over $E$, and a realization of the unitary frame. Let $x$ be a Weil lift of minus one under normalized reciprocity, and $s$ an element outside the Weil subgroup of $D$. Write $j^*$ for the reversed position and $t_j=t(e_j)$ for evaluation of a torus on an absolute coordinate.

`UnitaryStandardTorusStatement` gives a single torus $t$ whose evaluation at each split central cocharacter $y$ gives the scalar action of $y(-1)$ on the actual inducing representation. `UnitaryBlocks.StandardTorus` specifies its further properties on every standard weight space $X_\chi$. The indexing set for each triangular diagonal consists of the positions $j$ at which the absolute coordinate restricts to $\chi$.

* Inside the subgroup, the diagonals at $x$ and $sxs^{-1}$ are respectively $t_j$ and $t_{j^*}^{-1}$.
* Outside the subgroup, $t_{j^*}=t_j^{-1}$ on all coordinates, and the diagonal at $x^2$ is $t_j/t_{j^*}$.

The Deligne component is the identity. Each diagonal allows a separate triangularization and a bijection of indices. This combines the interval and residual parameter calculations needed for the induced and Asai blocks in the unitary case of AGIKMS, Appendix A.6, Lemma A.6.1.
