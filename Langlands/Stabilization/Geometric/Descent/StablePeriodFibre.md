# Unfolding one fibre of the stable period

Arthur, *A stable trace formula II. Global descent formulas*, §2, pp. 26–28, uses the integral in (2.11) to obtain the factor in (2.13). This module isolates the integration step for one bounded lift $x$ with connected reductive full centralizer. Write $U=Z_{S,o}$, $L=Z_S^1$, and $D$ for the bounded classes above the stable class of the projection of $x$, as in `CentralQuotient.boundedClasses`. Let $n$ be the number of rational points of the component scheme of the centralizer of the projected point.

Use a `CentralPeriod` $P$ and `LiftVolume` $V$ with quotient Haar measure $m$ and measure $dz$ on $L$. The compatibility in `LiftVolume` uses counting measure on the diagonal image. The diagonal $U\to L$ is injective by the compatibility of the torus embedding with localization, injectivity of rational localization at any one archimedean place, and the central closed immersion. Thus `LiftVolume.units` reindexes the quotient integration formula by $U$ with no additional multiplicity.

A `StableIntegrand` gives values $f_c(z)$ for $c\in D$ and $z\in L$, satisfying
$$f_{[wx]}(z)=f_{[x]}(wz)\qquad(w\in U).$$
Its weighted function $F(z)=f_{[x]}(z)\zeta(z)$ must be continuous and compactly supported. These hypotheses concern the combined integrand at a class. Verifying them for the stable distributions is a separate analytic and equivariance question.

`StableIntegrand.integrates` proves integrability on the quotient and the formula
$$\int_{U\backslash L}\Big(\sum_{c\in D} f_c(z)\Big)\zeta(z)\,dm(z)
= n^{-1}\int_L F(z)\,dz.$$
Indeed the character is invariant under the rational units by the unramified hypothesis. At each $z$, the series for $F(wz)$ is summable by compatibility of the measures. Regrouping with `hasSum_boundedClasses` gives the weighted class series with the reciprocal multiplicity. The periodized function already descends to the quotient, so the integral formula follows by scaling and pointwise equality.

`integrates_expansion` further evaluates the right hand side for any finite expansion $F=\sum_j b_j u_j$ with integrable $u_j$. Only the sum needs the translation law, allowing the terms to be permuted by the stabilizer.
