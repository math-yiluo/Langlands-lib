# Unramified twists of genuine principal-series inducing data

This module gives the unramified character and Iwasawa multiplier used to
vary the genuine principal series in Kazhdan–Patterson §I.2. Take a
nonarchimedean local field \(F\) and a uniformizing element \(\varpi\).
Write \(\operatorname{ord}(a)\) for the integral order of a field unit
\(a\in F^\times\) with \(\operatorname{ord}(\varpi)=1\).

For diagonal parameters \(z=(z_i)_i\) in \((\mathbb C^\times)^r\),
`kpUnramifiedDiagonalCharacter` is
\[
 \chi_z(t)=\prod_i z_i^{\operatorname{ord}(t_i)}.
\]
The module uses the field character of `UnramifiedPrincipalSeries` in
each position. The parameters include the simple-root chart of §I.2.
For \(r=s+1\), simple-root parameters \(X_i\) for \(0\le i<s\) give
\(z_0=X_0,\ z_i=X_i/X_{i-1}\) at interior positions, and
\(z_s=X_{s-1}^{-1}\), with \(z_0=1\) when \(s=0\).

## Covered inducing datum

For a central normalized two-cocycle \(\sigma\) of \(\mathrm{GL}_r(F)\) with
values in \(\mu_n(F)\) and local splitting data \(D\), the covered torus
carries the topology induced by `D.topology`. Its coordinates are
continuous because they and their inverses are diagonal entries of the
projection and of the projection of the inverse. The product character
`kpUnramifiedTorusCharacter` is locally constant on this torus. It is
trivial on the coefficients, which project to the identity matrix.
`KPPrincipalSeriesCharacter.unramifiedTwist` multiplies the genuine
inducing character by this pullback on its maximal commutative subgroup.
The defining coefficient equation still holds for the same faithful
character. In particular these constructions apply to the parameter-\(c\)
Kazhdan–Patterson cocycle with the local splitting data.

## Iwasawa multiplier

For positive rank write \(g=u\operatorname{diag}(\varpi^{\lambda_i})k\),
where \(u\) is upper unipotent and \(k\) is integral invertible.
`kpUnramifiedIwasawaMultiplier` is \(\Omega_z(g)=\prod_i z_i^{\lambda_i}\).
The Iwasawa exponent is unique. The module proves invariance under the
upper unipotent on the left and the integral subgroup on the right, and
\(\Omega_z(\operatorname{diag}(t)g)=\chi_z(t)\Omega_z(g)\). For the latter
identity conjugation by the diagonal preserves the upper unipotent. Factoring
the uniformizer powers out of \(t_i\) leaves a diagonal integral unit
matrix that can be absorbed on the right. Pulling the multiplier back to
the cover uses its actual projection to \(\mathrm{GL}_r(F)\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §I.2, printed p. 62 (PDF p. 29), twists \(\omega_s\) and sections
\(\Omega_s\). See §I.1, pp. 58–59 (PDF pp. 25–26), for the inducing
characters and simple-root coordinates.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
