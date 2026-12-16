# Sections and loop points

The pullback adjunction identifies sections of the disc group on the
disc and on the puncture with positive loops and loops respectively.
This comparison is needed to express the coset map of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.1, p. 39, in terms of sections.

Given \(Z\xrightarrow{j}D\) over \(S\), `sectionsEquiv` takes a map from
\(Z\) over \(D\) to \(G_D\) to its composite with \(G_D\to G\).
The multiplicative adjunction `baseChangePointsEquiv` gives the equivalence
after identifying the two structure maps of \(Z\) to \(S\) by the triangle
for \(j\). `positiveEquiv` uses the identity of the disc for \(j\),
and `loopEquiv` uses the inclusion of the puncture. `restrict_positive`
computes both projections to \(G\) and uses associativity to identify
restriction of sections with the positive loop homomorphism.
