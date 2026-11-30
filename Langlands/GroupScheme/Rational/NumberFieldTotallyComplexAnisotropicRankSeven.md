# Anisotropic factors of rank at most seven over totally complex number fields

Module:
`Langlands.GroupScheme.Rational.NumberFieldTotallyComplexAnisotropicRankSeven`.

## Statement

`NumberFieldTotallyComplexAnisotropicRankSevenStatement` assumes
`NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement`, isotropy of
trialitarian simply connected D₄ over totally complex number fields. Under
this assumption it concerns a totally complex number field `F` and an affine,
locally finite-type group `G` over `F` with Tits index data `d`. If `G` is
simply connected, absolutely almost simple and anisotropic, `d` has at most
seven vertices, and `d` has no Cartan matrix `CartanMatrix.A n`, then the
Cartan matrix of `d` is `CartanMatrix.E 6` or `CartanMatrix.E 7`. The claim
concerns the absolute Cartan entries of the supplied `TitsIndexData`.

`TitsIndexData.hasCartanMatrix_E6_or_E7_of_rankSeven_anisotropic_nonTypeA`
proves the conclusion for given data, and
`numberFieldTotallyComplexAnisotropicRankSeven` proves the statement.

## Origin

This is the lower-rank classification step of the cubic E₈ argument in
Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8:
Lemma 6.32 produces a semisimple subgroup outside type A, and the proof of
Theorem 6.29 on printed pp. 381–382 applies the isotropy results in lower rank
of Theorem 6.26, printed pp. 352–356. After treating E₆ and E₇, the source
states on p. 382 that for groups of type E₈ the argument is analogous. The F₄
step uses the long-root subgroup described on printed p. 371. The registered
source is `platonov-rapinchuk-1994-algebraic-groups-number-theory` (SHA-256
`c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`).

The statement extends `NumberFieldTotallyComplexAnisotropicRankSixStatement`
(rank at most six, conclusion E₆) to rank at most seven; the types E₆ and E₇
are left as the two possible conclusions.

## Proof

The proof applies the actual Cartan classification
`absolutelyAlmostSimpleCartanClassification`. Type A is excluded by hypothesis
and type E₈ by the rank bound. In types B and C the quadratic isotropy lemmas
`TitsIndexData.not_isAnisotropic_of_typeB_totallyComplex` and
`TitsIndexData.not_isAnisotropic_of_typeC_totallyComplex` contradict
anisotropy. In type G₂ the split rank is two by
`TitsIndexData.splitRank_eq_two_of_typeG2_totallyComplex`, while an
anisotropic group has split rank zero.

In type D₄, whose central vertex is numbered 1 in `CartanMatrix.D 4`, a leaf
fixed by the star action allows the classical type-D isotropy theorem
`numberFieldTotallyComplexClassicalTypeDIsotropy` after renumbering; if every
leaf is moved by some Galois element, the trialitarian hypothesis applies. In
type Dₙ with `n` from 5 to 7 the star action fixes the vertices away from the
fork, so the classical theorem applies. An anisotropic F₄ would contain, by
`typeF4LongRootSubgroup`, an anisotropic simply connected absolutely
almost-simple D₄ subgroup given by the long roots relative to the maximal
torus of the supplied index; the D₄ argument excludes this case. The remaining
types are E₆ and E₇.
