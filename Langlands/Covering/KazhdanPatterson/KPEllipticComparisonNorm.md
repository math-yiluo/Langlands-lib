# Norm one for finite discrete elliptic comparisons

`kpEllipticComparisonNorm` proves `KPEllipticComparisonNormStatement`. Take a nonarchimedean local field $F$ of characteristic zero containing a primitive $n$th root of unity, $r,n>0$, and the locally split Steinberg cover of $\mathrm{GL}_r(F)$ with either Hilbert sign and determinant twist parameter $c$. Let $\pi$ be irreducible and square-integrable modulo the center with scalar character trivial on $\mu_n(F)$. Let $(\rho_i)$ be a finite family of pairwise inequivalent irreducible representations of the cover, genuine for the same faithful coefficient character $\epsilon$, square-integrable modulo the center for the given quotient Haar measure, and with a common unitary central character.

Suppose that whenever $x^n$ is regular elliptic there are local character values $a_i$ of $\rho_i$ at $x^*$ and $b(t)$ of $\pi$ for $t^n=x^n$ satisfying
$$
\Delta(x^n)|n|_F^r\sum_i m_i a_i
=|n|_F^r C^{-1}\sum_{t^n=x^n}\Delta(t)b(t)\epsilon(x^*/t^*).
$$
Here $C$ is the character lift constant and $\Delta$ the square root of the absolute Weyl discriminant. Then the complex coefficients satisfy
$$
\sum_i |m_i|^2=1.
$$

## Derivation

Choose representatives for the rational Weyl tori and Haar measures on the ordinary and covering torus quotients by the ambient centers. Both sets of measures exist by closedness and local compactness. Choose character values on the regular loci. The linear norm theorem `kpLinearEllipticNorm` gives a sum of normalized integrals equal to one, and `kpFiniteEllipticNorm` gives a sum equal to the sum of squared coefficient norms.

Compare the integrals term by term. The covering integrand vanishes outside good regular classes by its defining formula. On an elliptic torus a regular power is regular elliptic. At such a power, `kpEllipticStarWeight` proves goodness of the corrected lift and the factor $(n/C)^2$ relating the two weighted squared norms. Uniqueness identifies the values supplied by the comparison with the chosen character functions. Thus `kpEllipticIntegralTransfer` gives equality of the normalized integrals on each elliptic torus. Summing and taking the resulting equality back to the reals proves the claim.
