# Proof of the norm-coordinate localization and obstruction formulas

`Langlands.BaseChange.Unitary.similitudeNormCohomologyExistence` proves
`SimilitudeNormCohomologyExistence`. The principal-idèle map preserves
norms and inclusions, so it induces the localization map.

First map the rational quotient to the quotient of the idèles of \(K\)
by norms and the principal scalar idèles from \(k\). This map is
injective. If a principal idèle is an idèle norm times a principal
scalar, divide it by that scalar and apply the cyclic Hasse norm
theorem. The localization kernel then maps injectively to the image of
the scalar idèles. In this image, principal idèles of \(k\) and norms
from \(M\) vanish by the norm base change formula. Thus the image is
finite by quadratic Artin reciprocity.

The pushout makes restriction
\(\operatorname{Gal}(P/K)\to\operatorname{Gal}(M/k)\) injective since an
automorphism is determined by its values on \(K\) and \(M\). Both
groups have order two, so this is an isomorphism. The Artin map of the
idèle norm to \(k\) therefore has kernel given by the principal idèles
of \(K\) times the norm image from \(P\). On scalar idèles this map is
the \(n\)-th power of the Artin map on the idèles of \(k\). In even
rank it descends to an isomorphism on the obstruction quotient. In odd
rank the scalar idèles surject onto the Artin quotient, making the
obstruction quotient trivial. On a group of exponent two the \(l\)-th
power is trivial for even \(l\) and the identity for odd \(l\).
