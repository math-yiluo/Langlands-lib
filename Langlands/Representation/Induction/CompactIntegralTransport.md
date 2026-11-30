# Coefficient transport through the compact quotient integral

Let \(\alpha\) be a continuous automorphism of \(G\) that preserves \(H\).
If \(\alpha^m=1\) for some \(m>0\), the Haar modulus of \(\alpha\) and that
of its restriction to \(H\) have \(m\)-th power one. Both moduli are
positive, so both equal one. The compatible quotient measure is therefore
preserved by the induced automorphism of \(H\backslash G\), by
`QuotientIntegration.IsCompatible.map_quotientAutomorphism`. This extends
the periodic change of variables used in
`Langlands.BaseChange.UnramifiedGenericSigmaNormalization.BruhatJacquet`.

For an intertwiner \(T\) into the coefficient action pulled back by
\(\alpha|_H\), `transportCoefficientCoinvariants` sends \([v]\) to
\([Tv]\) in the original target coinvariants.
`compactCoinvariantIntegral_transport` takes sections satisfying
\(f'(\alpha g)=T f(g)\). On a quotient representative, the simple
integrand of \(f'\) composed with the quotient automorphism is the
simple integrand of \(f\) followed by the coinvariant map. Measure
preservation removes the precomposition from the integral, and the
linear map commutes with the finite fiber sum.
