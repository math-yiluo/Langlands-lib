# Continuous densities from summable character moments

Let $X$ be compact Hausdorff with a Borel probability measure and a separating family of continuous unitary characters closed under multiplication and conjugation, indexed by an additive group. Assume every nontrivial indexed character has mean zero. For a bounded complex linear functional $L$ on $C(X,\mathbb C)$, `characterDensity` forms the series
$$
D=\sum_i L(\overline{e_i}) e_i.
$$
If the coefficients are absolutely summable, the series converges in the supremum norm since the characters have norm one. The norm of the density is bounded by the sum of absolute values.

`integral_characterDensity` proves $L(g)=\int Dg$ for all continuous $g$. Apply the continuous integration pairing term by term against each conjugate character and use orthogonality. This gives agreement on all characters. The kernel of the difference of the functionals is closed and contains their linear span, which is dense by the character algebra result in `EqualAnalyticFourierSeries`.

`weightedImageFunctional` gives the functional $g\mapsto\int f(y)g(q(y))\,d\mu(y)$ for a measurable map into the compact space and an integrable weight. The bound by the integral of $|f|$ times the supremum norm gives continuity. This construction allows a continuous density to be obtained directly from the moments of a weighted image measure.
