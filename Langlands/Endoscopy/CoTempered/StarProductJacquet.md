# Jacquet restriction in one tensor coordinate

Let $G$ and $H$ be locally compact nonarchimedean groups, and let $T$ be a group equipped with a topology. Take a continuous homomorphism $p:G\to T\times H$. Let $N\subseteq G$ and $U\subseteq H$ be closed subgroups, normalized by $A$ and $M$ respectively. Suppose $p$ takes $N$ isomorphically as a topological group onto $1\times U$, and the second component on $A$ is given by $f:A\to M$.

For smooth complex representations $Y$ of $T$ and $Q$ of $H$, `StarProductJacquetStatement` identifies the normalized Jacquet module along $N$ of the pullback of $Y\boxtimes Q$ with the pullback of $Y\boxtimes r_U Q$ along $a\mapsto(p_1(a),f(a))$. No surjectivity of $p$ is required.

This generalizes the residual-coordinate calculation of `StarMiddleJacquet`. The extracted GL rank and the rank of the inducing segment can now differ. The calculation is a derived ingredient for the geometric terms in the derivative argument of AGIKMS, §7.5, pp. 131–132, and Appendix C, Theorem C.4.4(1), pp. 175–176.
