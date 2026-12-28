# The Weyl discriminant on a rational torus

The comparison of group and Lie algebra orbital integrals near the identity in AGIKMS Appendix D.3–D.4 involves two descriptions of the group discriminant. The Langlands–Shelstad factor $\Delta_{IV}$ uses a ratio of square roots of absolute values of root products. The orbital integral normalization in `Weighted.TwistedUnitIntegral` uses the determinant on a quotient of the Lie algebra. `RootDiscriminantStatement` gives the identification needed for each term of the ratio.

Let $G$ be connected reductive over a nonarchimedean local field $F$, let $i:T\to G$ be a maximal torus, and let $K$ be a separable closure. Take $t\in T(F)$ such that $\alpha(t)\ne 1$ for every root in $R=R(T_K,G_K)$. Put $A=1-\operatorname{Ad}(i(t))$ on $\mathfrak g(F)$ and let $z$ be the determinant induced by $A$ on $\mathfrak g(F)/\ker A$. Its image in $K$ is
$$
\prod_{\alpha\in R}(1-\alpha(t)).
$$
The square root of the residue-normalized absolute value of $z$ equals `weylDiscriminant` for the same absolute value, root set and point. The latter convention uses the opposite sign inside each factor. This comparison includes the empty root set.
