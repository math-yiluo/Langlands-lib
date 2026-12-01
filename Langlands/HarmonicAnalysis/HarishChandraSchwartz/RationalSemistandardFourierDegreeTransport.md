# Formal degrees in the actual semistandard Weyl comparison

The inverse-formal-degree factors in Waldspurger V.2 and V.3.1 use the
split-central quotient Haar normalization of I.1. The source and target fiber lemmas identify those factors in the dynamic comparison with the ones in
the intrinsic semistandard Fourier fibers at each actual inducing
representative.

For `sourceFiberFormalDegree_eq`, unitary twisting preserves the inducing
formal degree. The literal Levi homeomorphism identifies the inducing
representations by pullback, and `SourceMeasure.comparisonQuotientHaar_map`
identifies the measures on their split-central quotients. The Schur
formal-degree pullback identity then gives equality with the intrinsic
source degree.

For `targetFiberFormalDegree_eq`, unitary twisting again preserves the
degree. The compatibility of the dynamic Haar data identifies the degree
of the conjugate with the dynamic source degree. On the intrinsic side,
`intrinsicWeylFormalDegree_eq` identifies the two degrees because
`SourceMeasure.weylQuotientHaar_map` transports Haar along the inverse
Levi conjugation that defines the target representative. Applying the same
Schur identity gives equality with the intrinsic source degree.

Reference: Jean-Loup Waldspurger, *La formule de Plancherel pour les groupes
p-adiques (d'après Harish-Chandra)* (2003), I.1, V.2 and V.3.1.
