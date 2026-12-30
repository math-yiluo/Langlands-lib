# Dilation on one regular Cartan

Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3, pp. 63–64, reduces the assertion for general test functions to the assertion for tests supported in an exponential chart. `CartanDilationStatement` gives the change of variables in the Cartan integral in that reduction. The weight can be any fixed function of the two quotient points.

Let $G$ be connected reductive over a nonarchimedean local field $F$ of characteristic zero. Fix a regular semisimple $x$, its Cartan subalgebra $\mathfrak t$ with additive Haar measure $dZ$, and a subgroup $S$ of the rational stabilizer of $x$. Give $S\backslash G(F)$ a measure $\nu$. For a weight $W$ on the square of this quotient, `fixedOrbitPair` evaluates

$$
 f(\operatorname{Ad}(p^{-1})Z)\,g(\operatorname{Ad}(q^{-1})Z)\,W(Sp,Sq).
$$

For regular $Z\in\mathfrak t$ this value is independent of the representatives. `fixedCartanPair` integrates this expression against $\nu\times\nu$, multiplies by $|D^G(Z)|_F$, and sets the result to zero off the regular locus. Write $J(f,g)$ for its integral against $dZ$.

For $s\in F^\times$ put $f_s(X)=f(s^{-1}X)$ and likewise for $g$. The statement gives

$$
 J(f_s,g_s)=|s|_F^{\dim_F\mathfrak g} J(f,g).
$$

This uses $s=\lambda^{-1}$ in the notation of V.3. The equality uses the total Bochner integral. Integrability of the outer density for $f,g$ implies integrability for $f_s,g_s$. Convergence of the inner orbital integrals and the initial outer integral require separate estimates.
