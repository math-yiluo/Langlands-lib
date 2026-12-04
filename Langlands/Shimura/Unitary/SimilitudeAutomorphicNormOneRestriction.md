# Restricting a central character to the real norm-one slice

The positive real scalar \(a\) acts through the central similitude
\(a\,1\), whose multiplier is \(a^2\). The scalar belongs to the stabilizer
of the chosen complex structure and acts trivially on the Lie algebra
by conjugation. Thus the group of positive real scalars gives the central
group used in `D.automorphicCharacterForms`.

The normalization `KottwitzReal.normalized` writes any real similitude
\(g\) as \(a(g)g_1\), where \(a(g)=\sqrt{|\nu(g)|}\) and
\(|\nu(g_1)|=1\). Given a character \(\chi\) of the positive scalars,
the defining action on automorphic forms gives
\(\varphi(g,h)=\chi(a(g))\varphi(g_1,h)\).
`automorphicCharacterNormOneRestriction` is therefore injective on the
space of actual automorphic forms with that character. The finite-adelic
coordinate \(h\) remains part of the restriction.
Under the Harris rank alternative the multiplier is positive, so
the norm-one slice is the actual unitary group via
`normOneUnitaryEquiv`.

The normalization uses the split-centre slice of `HarrisKottwitzRealTests`.
See Kottwitz, *Points on Some Shimura Varieties over Finite Fields*,
§4, and Borel–Jacquet, *Automorphic Forms and Automorphic
Representations*, §§4.3 and 4.6, for the use of fixed central characters
in the automorphic realization.
