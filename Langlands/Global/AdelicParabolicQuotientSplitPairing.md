# A parabolic section paired against an ambient function

Fix a standard parabolic $P=MU$ in a standard family and an Iwasawa compact $K$ for the minimal parabolic. Let $f$ be measurable and invariant on the left by $P(F)$ and $U(\mathbb A)$. Let $\varphi$ be continuous and rational-invariant. Assume that $f\overline{\varphi}$ is integrable over $P(F)\backslash G(\mathbb A)^1$.

`averagedSectionPairing` is the product $f\overline{\varphi_P}$ with the constant term along $P$. The theorem `exists_integral_parabolicQuotient_pairing_eq_split` gives a positive real normalization $c$ independent of both inputs such that

$$
\int_{P(F)\backslash G(\mathbb A)^1} f(g)\overline{\varphi(g)}\,dg
= c \int \delta(x) \int f(a(x)mk)\overline{\varphi_P(a(x)mk)}\,d(m,k)\,dx.
$$

Here $x$ runs over the relative coroot coordinates with Lebesgue measure, $a(x)$ is the corresponding split point, and $\delta$ is `relativeSplitCoordinateDensity` converted to a real number. The inner measure is `leviCompactMeasure`, the product of Haar measure restricted to a rational fundamental domain in $M(\mathbb A)^1$ with Haar probability on $K$. The theorem proves integrability of the inner integrand for almost every $x$ and integrability of the weighted inner integral as a function of $x$.

## Proof

This extends the split integration argument of `AdelicParabolicQuotientSplitIntegral` to a product whose second factor can vary along the radical. In the shell coordinates for the parabolic quotient, `integral_shell_eq_integral_average` reassociates the product measures and applies Fubini with the radical inside. Invariance takes $f$ outside the radical integral. The normalized fundamental-domain formula `integral_radicalFundamentalDomain_eq` replaces the integral of the other factor by the conjugate of its constant term.

The coroot chart transports the split measure with its modular density. The density is finite and positive, and the Haar normalization is nonzero. The proof transfers the almost-everywhere assertion and uses the integrability criterion for a measure with density to obtain the weighted integrability assertion. Finally `integral_relativePositive_eq_coroot` gives the displayed integral with the same normalization.
