# The quadratic Fourier identity from Poisson summation

This is a direct consequence of Poisson summation and integration over a fundamental domain, useful for the nonzero quadratic terms in the unitary volume comparison. Let $X$ be a measurable abelian group with translation and negation invariant measure $\mu$. Write $b$ for a circle-valued bicharacter and assume
$$q(x+y)=q(x)q(y)b(x,y),\qquad q(\gamma)=1\quad(\gamma\in\Gamma)$$
for a countable subgroup $\Gamma$ admitting an additive fundamental domain. Use the positive sign in `phaseFourier`, so $\widehat f(y)=\int f(x)b(x,y)\,d\mu(x)$.

`phaseTranslate` gives $g_y(x)=f(x-y)b(x-y,y)$. Translation invariance gives $\widehat g_y(z)=\widehat f(y+z)b(y,z)$. Assume that the two lattice sums of $g_y$ and $\widehat g_y$ agree for each $y$. Multiplying by $q(y)$ gives
$$\sum_{\gamma\in\Gamma}\widehat f(y+\gamma)q(y+\gamma)
=\sum_{\gamma\in\Gamma} f(\gamma-y)q(\gamma-y)^{-1}.$$
Indeed $q(\gamma-y)q(y)b(\gamma-y,y)=1$. Reindexing by negation makes the right side the periodization of the reflected function.

`integral_periodization` interchanges summation and integration on the fundamental domain using the unfolded integral of the norm. For integrable $f,\widehat f$ and measurable $q$, both phase products are integrable since the phases have norm one. Unfolding both sides and using negation invariance proves `integral_quadraticPhase_fourier`,
$$\int \widehat f(x)q(x)\,d\mu(x)=\int f(x)q(x)^{-1}\,d\mu(x).$$
The normalization of the measure and the compatibility of the pairing with the lattice enter through the assumed Poisson equalities.
