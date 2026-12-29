# Unfolding a compact truncation on two regular orbits

`UnfoldedWeylStatement` adapts the change of variables in J. Arthur, *A local trace formula* (1991), p. 21, (3.5), to the Lie algebra kernel of J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3, p. 63. It uses the full regular centralizer in both quotient variables. Arthur also uses a split subtorus in the weight. The formula here keeps the entire torus integration inside the weight.

Let $G$ be connected reductive over a nonarchimedean local field of characteristic zero. In the notation of [TruncatedWeyl](TruncatedWeyl.md), take a closed subgroup $A$ acting trivially on the rational Lie algebra, with Haar and quotient measures satisfying the Weil formula for the given group Haar measure. For any compact open $U\subset A\backslash G$, there exists a nonnegative continuous compactly supported real function $b$ on $G$ with

$$\int_A b(ag)\,da=1_U(Ag).$$

This equality defines `IsCutoffLift`. The expansion holds for every such lift, including signed lifts. At a regular semisimple $X$ with centralizer $T$, define

$$w_b(Tx,Ty)=\int_T b(x^{-1}ty)\,dt.$$

The integral converges absolutely, is independent of the representatives, and gives a continuous function `torusWeight`. Write $d\dot x=dg/dt$. The integral in `unfoldedOrbital` is

$$\int_{(T\backslash G)^2} f(\operatorname{Ad}(x^{-1})X) f'(\operatorname{Ad}(y^{-1})X)\,w_b(Tx,Ty)\,d\dot x\,d\dot y.$$

It converges absolutely. With the factor $(N.b(X)/N.a)\,|D^{\mathfrak g}(X)|_F$ it equals `truncatedOrbital` pointwise. Both terms are defined to be zero off the regular semisimple locus. The normalized terms integrate absolutely on every Cartan in the chosen finite system, and summing with inverse rational Weyl orders gives the original truncated kernel. This identity concerns a fixed cutoff and makes no asymptotic assertion.
