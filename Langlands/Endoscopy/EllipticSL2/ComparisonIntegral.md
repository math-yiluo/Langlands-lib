# Character integrals in the two presentations of the elliptic torus

This is the integration consequence of the dual twists in Kaletha,
*Covers of reductive groups and functoriality*, §4.7, pp. 69–70, in the
elliptic example of *Lectures on the Stable Trace Formula with Emphasis
on SL₂*, Example 3.37. We use the topological character comparison of
`ComparisonCharacter` and the measures of `ComparisonMeasure`. All
characters here are continuous complex characters. The pairing integrates
the test times the representation character, without complex conjugation.

Let \(F\) be a proper nontrivially normed field of characteristic zero,
\(E/F\) quadratic, \(T=E^1\), and let \(dt\) be Haar measure on \(T\).
Assume `LocalClasses d` for the cover. Given a character \(\rho\) of
\(E^\times\), an auxiliary test \(A\) transforms under scalars by
\(\rho|_{F^\times}\), and the auxiliary character \(\eta\) restricts to
\(\lambda_1=(\rho|_{F^\times})^{-1}\). Consequently
\[
   [y]\longmapsto A(y)\eta(y)
\]
is well defined on \(E^\times/F^\times\). `auxiliaryCharacterProduct`
constructs it by quotient descent. Continuity follows from the quotient
topology when \(A\) is continuous. Compactness gives integrability there,
and also on the root cover for a continuous genuine test times a genuine
character.

For a continuous genuine test \(f\) and a genuine character \(\xi\),
take \(A\) and \(\eta\) to be their images under `auxiliaryComparison`
and `characterComparison`. With \(s\) the root section,
`integral_characterComparison` and its two component formulas give
\[
  \int_{E^\times/F^\times} A(y)\eta(y)\,d[y]
    =\int_T f(s(z))\xi(s(z))\,dt(z)
    =\int_{\widetilde T} f(p)\xi(p)\,dp .
\]
The first equality evaluates `comparison_product` on the section above
\(y/\bar y\) and then uses the Hilbert quotient isomorphism. In the
second equality each factor on the cover acquires a sign from changing
the lift. Their product descends since the sign squares to one. The
projection preserves measure with probability on each two-point fiber.

In particular, for a continuous function \(g\) on \(T\) and character
\(\theta\), `integral_genuineEquiv` and `integral_auxiliaryLift` reduce
both evaluations to \(\int_T g(z)\theta(z)\,dt(z)\). The change of
variables on the auxiliary quotient even holds for arbitrary \(g\) with
the totalized Bochner integral. The identities concern the endoscopic
torus alone and require no packet character identity for the source group.
