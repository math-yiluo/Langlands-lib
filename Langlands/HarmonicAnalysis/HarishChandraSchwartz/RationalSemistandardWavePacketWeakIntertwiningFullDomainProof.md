# Convergence of the opposite intertwining integral at the regularized parameter

The theorem `commonLeviRegularizedFullDomain` proves
`CommonLeviRegularizedFullDomainStatement`. For the conjugated inducing
representation \(B_g\), the parameter \(z_g\delta_{\bar P'}^\varepsilon\) lies
in the full domain of \(J_{P' \mid \bar P'}\) for every \(\varepsilon>0\).
This is the specialization of Waldspurger IV.2.1 to the regularization in
the semistandard wave packet pairing.

The source normalization supplies the maximal split torus. The proof chooses
a special compact for that torus and uses `pairFullDomainRegion_changeCompact`
to transfer the result to the original Haar scale. It identifies the common
Levi with the literal Levi of the target and pulls the square-integrable
inducing representation to the corresponding Levi model. Square integrability
passes to the quotient by its split component. The resulting coefficient
bound by the Levi spherical function \(\Xi^M\) transfers back to the common
Levi. The norm of the transported unitary factor is one, so the twisted
coefficient bound acquires the factor \(\delta_{\bar P'}^\varepsilon\).

For \(u=xnk\in U'\), with \(x\in M\), \(n\in\bar U'\) and \(k\) in the special
compact, `scalarIntegrand_bound` bounds a smooth-dual test at the identity by
a constant times
\[
  \delta_{\bar P'}(x)^{1/2}\Xi^M(x)\delta_{\bar P'}(x)^\varepsilon .
\]
The two positive half-moduli used by the normalized induction and the
opposite Iwasawa estimate agree because they are formed from the Haar
character of the same radical. The height comparison
`oppositeIwasawa_modulusHeightComparison` gives a bound of the form
\(c\,\sigma(x)\le C_0-\log\delta_{\bar P'}(x)\), with \(c>0\).
Consequently, for the exponent \(a\) supplied by
`oppositeIwasawaLeviWeightIntegrability`,
\(\delta_{\bar P'}(x)^\varepsilon\le H(1+\sigma(x))^{-a}\)
with \(H\) independent of the factorization. The scalar test is thus bounded
by a constant times the integrable majorant on \(U'\).

The opposite radicals have trivial intersection. The proof composes the
identification of the literal target radical with the quotient chart,
preserving the Haar measures normalized at the special compact. The scalar
test is measurable on the quotient and remains measurable after pullback.
Integrability on the radical gives integrability on the quotient, and
right translation reduces every evaluation point to the identity.
Admissibility of the twist and squared-modulus compatibility identify this
scalar domain with the full standard intertwining domain.

The estimates used in the proof formalize Waldspurger II.3.4 and II.4.3.
See J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), Proposition IV.2.1,
printed p. 284. [DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)
