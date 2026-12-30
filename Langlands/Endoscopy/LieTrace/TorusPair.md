# The two-test Cartan term in exponential coordinates

Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3, pp. 63–64, uses the group trace formula on extensions by zero from an exponential chart. `TorusPairStatement` gives the comparison for a single Cartan term, including the support assertion needed to integrate over the whole torus.

Let $G$ be a connected reductive group over a nonarchimedean local field $F$ of characteristic zero. Fix a regular semisimple $x\in\operatorname{Lie}(G)(F)$ and write $T$ and $\mathfrak t$ for its rational centralizer and Cartan subalgebra. Let $e$ be a trace chart for the normalized kernel. A chart extension $\varphi$ of $f$ at scale $s$ takes the value $f(s^{-1}X)$ at $e(X)$ and is zero outside the chart. The scaled test must be supported inside the chart domain.

Given a neighborhood $U$ of zero in $\mathfrak t$, all sufficiently small $s\in F^\times$ have the following property. If $\varphi(p^{-1}tp)\ne 0$ with $t\in T$ and any rational $p$, then $t=e(Z)$ for some $Z\in U$ in the chart domain. The bound on $s$ depends on the first test and the neighborhood and is uniform over the conjugating elements.

Take another chart extension $\chi$ of $g$ at the same scale. Fix $S\le T$, a measure $\nu$ on $S\backslash G(F)$, and a weight $W$ on the square of this quotient. Use for $D(t)$ the absolute value of the determinant of $1-\operatorname{Ad}(t)$ on the quotient by its kernel. Then `fixedTorusPair` satisfies

$$
\int_T D(t)\int_{(S\backslash G(F))^2}
  \varphi(p^{-1}tp)\chi(q^{-1}tq)W(Sp,Sq)\,d\nu(Sp)\,d\nu(Sq)\,dt
=b(x)|s|_F^{\dim_F\mathfrak g}\int_{\mathfrak t}J(f,g)(Z)\,dZ .
$$

Here $J(f,g)$ is `fixedCartanPair` with the same quotient, measure and weight. The torus measure is the stabilizer measure of the kernel and $dZ$ is the self-dual Cartan measure. The exponential transports $b(x)dZ$ to $dt$ locally. Integrability of $J(f,g)$ implies integrability of the outer group density. The identity uses total Bochner integrals. Initial convergence requires separate estimates.
