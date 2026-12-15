# Spectral norm from a projected diagonal

`DiagonalSquareExpansion P k σ κ a` records an absolutely integrable expansion on each compact cutoff. The diagonal is the squared norm of the projection of the row $k(y)$ onto $P^\perp$ in $L^2(\mu)$. The terms at $(y,x)$ are $a_j(y,x)\overline{a_j(y,x)}/\kappa^2$, integrated in $y$ on the cutoff and in $x$ against $\sigma$, then summed over $j$. This is the specialization to two identical tests of the form of expansion in `KPRankTwoEisensteinCutoff`.

`DiagonalSquareExpansion.bound` assumes a positive scale, continuous rows, measurable coefficients continuous in the spatial variable, and the topological and measure hypotheses of `PositiveCutoffIdentity.pointwise`. It proves

$$
\left(\int_{J\times X}|a_j(y,x)|^2\,d(\#\times\sigma)\right)^{1/2}
\leq \kappa\,\|k(y)\|
$$

at every point. The terms are nonnegative, so the pointwise inequality for positive expansions applies. Multiplying by $\kappa^2$ inside the nonnegative integral recovers the squares. The orthogonal projection contracts the norm, and taking square roots in the extended nonnegative reals gives the result.
