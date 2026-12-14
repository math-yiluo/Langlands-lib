# Norm and isolation in a finite discrete trace comparison

`kpFiniteTraceNorm` proves `KPFiniteTraceNormStatement`. Work over a characteristic-zero nonarchimedean local field containing a primitive $n$th root of unity with the locally split Steinberg cover of $\mathrm{GL}_r(F)$ for either Hilbert sign, $r,n>0$, determinant parameter $c$, and faithful coefficient character $\epsilon$. Given Haar measures on the ordinary scalar group and on the cover, there exist Haar measures $\mu$ on the ordinary group and $\nu_Z$ on the covering center with the following property.

Let $\pi$ be irreducible and square-integrable modulo the center with scalar character $\omega$ having open kernel and trivial restriction to $\mu_n(F)$. Let $(\rho_i)$ be a finite family of pairwise inequivalent irreducible genuine representations for $\epsilon$, square-integrable modulo the center with a common unitary central character. Assume that for every pair of test functions matching under central averaging with these measures and $\omega$, with the covering test supported over regular semisimple elements of determinant in $F^{\times n}$, the traces satisfy
$$
\sum_i m_i\operatorname{tr}\rho_i(\widetilde f)
= |n|_F^r C^{-1}\operatorname{tr}\pi(f)
$$
for the character lift constant $C$. Then $\sum_i|m_i|^2=1$. For any $i$ with $m_i=1$, the representation $\rho_i$ satisfies `IsKPCharacterLift` for $\pi$.

## Derivation

Compute the diagonal restriction of the cocycle from the Steinberg defect relation and skew symmetry. Take the measures supplied by `kpFiniteTraceCharacter`. Its pointwise comparison on regular powers restricts to the hypothesis of `kpEllipticComparisonNorm` on regular elliptic powers. This gives the norm assertion. If a coefficient is one, the sum of its squared norm and that of any other coefficient is at most one, so all others vanish. Substitute this in the original comparison on all regular powers and cancel the nonzero factor $|n|_F^r$. The result is the full character lift identity.
