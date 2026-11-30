# Isotropy of a full-dimensional descent of the E₇ derived Levi

Module:
`Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8E7LeviIsotropy`.

## Statements

Both theorems assume
`NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement` and concern a
totally complex number field `F` and a Galois extension `K/F` of degree 3.

`not_isAnisotropic_of_cubicSplitPinning_typeE7` applies to an affine, locally
finite-type, simply connected group `H` over `F` whose base change `H_K` has a
split pinning numbered by `CartanMatrix.E 7`. It proves that `H` is not
anisotropic.

`not_isAnisotropic_of_cubicBaseChange_closed_typeE7` applies to an affine,
locally finite-type, semisimple group `A` over `F` of Lie dimension at least
133. It assumes a closed embedding of `A_K` into a simply connected affine
group `D` over `K` of Lie dimension 133 with a split pinning numbered by
`CartanMatrix.E 7`. It proves that `A` is not anisotropic.

`NumberFieldTotallyComplexTypeE8E7LeviIsotropyStatement` is the second theorem
with all data quantified, and `numberFieldTotallyComplexTypeE8E7LeviIsotropy`
proves it.

## Origin

In the cubic E₈ argument of Platonov and Rapinchuk, *Algebraic Groups and
Number Theory* (1994), §6.8, Lemma 6.32 (printed pp. 380–381) produces a
semisimple subgroup outside type A, which the proof of Theorem 6.29 (printed
pp. 381–382) shows to be isotropic by the theorems in lower rank. After
treating E₆ and E₇, the source states on p. 382 that for groups of type E₈ the
argument is analogous. These theorems treat the subgroup when it fills the E₇
derived Levi. Such a subgroup is split by the cubic extension, so the cubic E₇
argument of the source applies to it: Lemma 6.32 for E₇ and the isotropy of
the resulting subgroup of lower rank. The registered source is
`platonov-rapinchuk-1994-algebraic-groups-number-theory` (SHA-256
`c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`).

## Proof

`not_isAnisotropic_of_cubicSplitPinning_typeE7` applies
`typeE7CubicSplitFactorDichotomy` to an anisotropic `H`. In the first
alternative the finite separable extension of `F` is a totally complex number
field, and `TitsIndexData.hasCartanMatrix_E6_of_small_anisotropic_nonTypeA`
shows that the anisotropic factor of rank at most six outside type A has type
E₆, which that alternative excludes. In the second alternative the semisimple
subgroup of dimension at least 78 embeds over `K` into the 78-dimensional E₆
derived Levi, and `not_isAnisotropic_of_cubicBaseChange_closed_typeE6`
contradicts its anisotropy.

`not_isAnisotropic_of_cubicBaseChange_closed_typeE7` compares Lie dimensions.
The injective differential of the closed embedding and the invariance of the
dimension under scalar extension show that `A_K` and `D` both have dimension
133. Both groups are smooth and connected, so the closed embedding is an
isomorphism by `Lie.isIso_of_mono_of_dimension_eq`. The proof pulls the split
maximal torus and the root datum of `D` back along this isomorphism and
reflects simple connectedness from `K` to `F`. Over a separable closure a Weyl
group correction (`StarActionIndependence.exists_weyl_comp_preserves_base`)
identifies the pulled-back numbering with the Cartan entries of an actual Tits
index of `A`, and `TitsIndexData.exists_numbered_splitPinning` gives a split
pinning of `A_K` numbered by `CartanMatrix.E 7`. The first theorem then
applies.
