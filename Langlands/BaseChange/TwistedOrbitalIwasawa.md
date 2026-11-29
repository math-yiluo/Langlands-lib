# Iwasawa integration on compatible orbital quotients

Let \(M\) be the standard Levi in \(G=\mathrm{GL}_n(E)\), \(U\) the
unipotent radical, and \(K\) the integral maximal compact subgroup.
Suppose the Haar measures on \(M\), \(U\), and \(K\) give mass one to
the integral points. Suppose a closed subgroup \(A\) of \(M\) is
identified with a closed subgroup \(H\) of \(G\) by the Levi embedding,
with the same subgroup Haar measure under the identification. Then
`quotientMeasure_eq_smul_iwasawa` writes the compatible measure on
\(H\backslash G\) as the pushforward of the product measure on
\((A\backslash M)\times U\times K\) along
\((Am,u,k)\mapsto H(muk)\), multiplied by the ambient Haar mass of \(K\).

The proof uses `iwasawa_measure_eq` on the ambient group with its
volume-one Haar measure. Haar uniqueness gives the new scale
\(\mu_G(K)\) for an arbitrary ambient Haar measure. The product
associator places \(U\) and \(K\) in the same factor, and
`quotientMeasure_eq_smul_map_product` gives the compatible quotient
formula from the ambient pushforward. This is the quotient form of
the Iwasawa integration used in Henniart–Lemaire (2011), II.4.5 (1).
