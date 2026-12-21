# Discriminants and centralizer measures at an archimedean place

`ArchOrbitalStatement` compares the source term in
`Endoscopy.Transfer.Archimedean.transferSum` with a normalized orbital
integral over the connected algebraic centralizer. Two operations enter
this comparison. Passing to the full centralizer divides the integral
by a rational index. Removing the moving torus from the discriminant
divides its square root by a different scalar.

## Discriminants

Arthur, *A stable trace formula I*, printed pp. 3, 15 and 17
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
uses the connected centralizer and the square root of the absolute value
of the first nonzero coefficient of the shifted characteristic polynomial.
Take the integral before central averaging in (1.1) at one archimedean
place, with the whole local group as domain before quotienting.
In a rational twisted chart write $T_p$ for the differential of
$\operatorname{Int}(p)\circ\alpha$. The extension of Arthur's scalar to
this chart is `archRoot`
\[
 A_p=\left|\operatorname{trailingCoeff}
       \det(XI+I-T_p)\right|_F^{1/2}.
\]
At a regular point the coefficient equals
$\det(I-T_p\mid\mathfrak g/\ker(I-T_p))$ by the comparison in
`WeylComparisonStatement`. At the identity twist the coefficient is
Arthur's ordinary generalized Weyl discriminant.

Shelstad, *On geometric transfer in real twisted endoscopy*, Annals 176
(2012), §2 pp. 1924–1925 and §5 p. 1937
(`shelstad-geometric-transfer-2012-pdf`, SHA-256
`bb761039f921423ff2ee994a65489ec1dd3935179f4109875b397f7721832a4d`),
omits the moving part of the pinned torus in the source determinant
in $\Delta_{IV}$. In `NormData` the determinant on that part descends
to `N.det`. Put $d=|\texttt{N.det}|_F^{1/2}$. The statement gives
\[
 d>0,\qquad d\,s_p=A_p,\qquad t_\delta=A_\delta,
 \qquad s_p,t_\delta>0,
\]
where $s_p$ is `sourceRoot` and $t_\delta$ is `targetRoot` on the
auxiliary group with twist $\varphi$. The Library uses
$|x|_F=\|x\|^{[F:\mathbb R]}$ for `RCLike` fields. The complex case,
with the squared modulus, extends the real calculation.

## Orbital integrals and transfer coefficients

Mœglin–Waldspurger, vol. I, I.2.4, printed pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
use the full discriminant in the integral and an inverse component
index in transfer. For a regular model of $p$ write $Z$ for its
centralizer on $F$-points and $U$ for the $F$-points of the algebraic
identity component. Thus $k_p=[Z:U]$ counts the rational cosets
`IdentityComponent.RationalComponentQuotient` of the model. Both
quotient measures use the same Haar measure on $G(F)$.
`Components` requires counting measure in the intermediate Weil
formula for $U\backslash Z$. Under this hypothesis the projection
$U\backslash G(F)\to Z\backslash G(F)$ pushes $\nu_U$ to $k_p\nu_Z$.

For a smooth compactly supported test $f$ on the source manifold put
\[
 I_p=A_p\int_{U\backslash G(F)}
      \omega(x)f(x^{-1}p\alpha(x))\,d\nu_U(x)
\]
when $\omega$ kills $U$, with value zero otherwise. Write $O_p$ for
`sourceOrbital`, the raw integral with $Z$ in place of $U$. Then
\[
 \omega|_Z\ne 1\ \Longrightarrow\ I_p=0,
 \qquad k_p^{-1} I_p=d\,s_p O_p .
\]
For a geometrically inner source twist, including the identity,
`N.det` is one and $d=k_p=1$.

For any unit-valued function on matching pairs, let $b_{\delta,p}$
denote its extension by zero. `rawFactor` is $b_{\delta,p}s_p/t_\delta$.
On any given finite set $R$ of rational orbit representatives as in
`N.Representatives`, the resulting conversion at fixed measures is
\[
 t_\delta\,\texttt{transferSum}
   =\sum_{p\in R}\frac{b_{\delta,p}}{d}\, k_p^{-1} I_p .
\]
In the notation on p. 35, $d^2$ corresponds to $d(\theta^*)$ and the
coefficient of $k_p^{-1}I_p$ there is $d\,\Delta_1$. The displayed
conversion leaves $b$ arbitrary. Identifying transfer factors,
establishing their transformation laws, transporting measures between
groups and proving convergence are separate questions. The identities
here use the Library's totalized integrals.
