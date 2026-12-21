# The weighted Lie integral at a centralizer position

Waldspurger, *Changement de caractéristique et intégrales orbitales pondérées*, §6.9, pp. 1805–06, separates a weighted orbital integral into finitely many terms and rewrites each term in (13). `PositionLieStatement` isolates this step from the geometry that supplies its hypotheses.

Write $S=G_x$, $T=H_b$, with $S=j(T)$ for a closed embedding $j:H\to G$. Haar measures on the stabilizers agree under this identification and the left quotient measures are compatible. For each representative $n_i$, `positionLieIntegral` is

$$
 \Delta_H(b)^{1/2}\int_K\int_{T\backslash H}
 v_Y(Sj(h)n_i k) f'_i(h^{-1}\cdot b)\,d\dot h\,dk,
$$

where $v_Y$ is the volume of the convex hull of the given ambient vertices. The outer integral uses the restriction of ambient Haar measure. The weight can vary with $k$.

Assume that the ambient weighted integrand is measurable and integrable, the orbit test is supported in the disjoint pieces $j(H)n_iK$, and its pullback there is $f'_i(h^{-1}\cdot b)$. Suppose also that $\Delta_G(x)^{1/2}=c\Delta_H(b)^{1/2}$. The statement gives integrability of the resulting product integrands and expresses the ambient `weightedLieIntegral` as the sum of these position integrals with coefficients

$$
 c\,\operatorname{vol}_H(j^{-1}(n_iKn_i^{-1}))^{-1}.
$$

This is the application of `PositionIntegralStatement` to the ambient hull volume times the orbit test. Equality of the tests is needed only for $k\in K$. The coefficient is kept outside the test to display the two normalizations absorbed into the test in (13).
