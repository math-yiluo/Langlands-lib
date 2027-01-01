# Ordinary inputs for signed-set covers over local fields

`SignedOrdinaryStatement` states the finite splitting field form of the
ordinary inputs to `Cover.GenuineCorrespondenceStatement`. It specializes
to the following actual projections and normalized families from
`TorusLLC.Laws` and its imports.

| Field | Projection | Family and convention |
|---|---|---|
| Characteristic-zero nonarchimedean local field | `nonarchProjection F` | `geometricFamily F`, with `geometricReciprocity F` |
| $\mathbb R$ | `MW.realWeilProjection` | `realFamily`, with `realReciprocity` |
| $\mathbb C$ | `complexProjection` | `complexFamily`, with `complexReciprocity` |

The nonarchimedean assertion includes `IsGeometricReciprocity`. The
restriction of a Weil element to any finite abelian extension of the
intermediate field is the geometric Artin symbol of its reciprocity image.
Thus a uniformizer corresponds on unramified extensions to the inverse of
arithmetic Frobenius. Over the real field the abelianization sends
$zj^b$ to $(-1)^b z\bar z$, and on the complex subgroup over the quadratic
extension it is the identity in complex coordinates. Over the complex
field the map is the identity. These are the conventions of
`TorusLLC.Reciprocity`, throughout in the direction from Weil elements to
units.

`SignedOrdinaryAt` ranges over every finite Galois normed extension $K/F$.
It includes existence of an embedding into the algebraic closure and makes
the assertions for **every** such embedding. Fields and Weil groups are in
`Type` as in `TorusLLC.NormalizedFamily`. The finite signed set can live in
any universe. The nonarchimedean hypotheses use a nontrivial norm on $F$
with the given local field topology, as needed for `NormedAlgebra F K`.

The maps are `SplittingCorrespondence.projection`, `artin` and `ofAbsolute`.
The first two are common to all tori and data at the chosen embedding. The
last depends on the torus and uses `liftCocycle` to pass to absolute
cocharacter coordinates. `IsSignedOrdinaryFamily` includes surjectivity of
the projection, the stabilizer norm product, `IsArtinFamily`, the ordinary
LLC laws, naturality for every morphism between tori split by $K$, and
`IsInductionCompatible` including symmetric pairs. The other conjuncts give
the embedded reciprocity comparison, the abelianization on each subgroup,
the induced formula on each subextension and evaluation on every fixed
cocharacter. In particular these are conclusions of the local statement.
No cover correspondence is an input.

The auxiliary theorem `unitCharactersSeparate` supplies separation of units
for a locally compact totally disconnected normed field in any characteristic.
The embedding in the field gives total disconnectedness of the units.
For distinct $x,y$, van Dantzig gives an open subgroup omitting $x/y$.
`HarmonicAnalysis.CharacterSeparation.exists_discrete_character` detects its
image on the discrete quotient, and pullback separates $x$ and $y$.

## Origin

The statement is derived from the ordinary evaluations and naturality used
in T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), §2 p. 1235, Theorem 3.4.3 and Lemma 3.4.4
pp. 1244–1245, §4.1 p. 1252, Corollaries 5.3.3–4 pp. 1264–1265,
Proposition 5.4.6 pp. 1267–1268 and (5.5.1) p. 1274. The source is
`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
The article allows arbitrary characteristic. The local specialization here
uses the three characteristic-zero families above. The field-independent
steps are formulated in `OrbitEvaluationStatement`, `SignedInductionStatement`
and `StabilizerRelationsStatement`.
