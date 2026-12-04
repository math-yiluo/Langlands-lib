# Frobenius reciprocity and Jacquet exactness for a covered block parabolic

This module concerns the normalized parabolic functors `kpNormalizedInduction`
and `kpNormalizedJacquet` (from `GenuineParabolicFunctors`) attached to a block
shape `B` of `r`, for a cover `σ.Extension` of `GL_r(F)` by `rootsOfUnity n F`
with local splitting data `D` and `(n : F) ≠ 0`. Every statement installs
`D.topology` on `σ.Extension`. The declarations are in the namespace
`Langlands.KazhdanPatterson`.

## The Jacquet functor on all smooth representations

`kpNormalizedJacquetSmoothFunctor σ D hn B` is the normalized Jacquet functor
of the block parabolic triple `kpParabolicTriple σ D hn B`, for the trivial
character of its lifted radical, on all smooth complex representations of the
cover (`normalizedLocalizationFunctor` of `trivialRadicalCharacter`). On a
genuine representation `X`, its value has the same underlying representation as
`(kpNormalizedJacquet σ D hn ε B).obj X`.

`kpNormalizedJacquetSmoothFunctor_exact` states that this functor maps short
exact sequences of intertwiners to short exact sequences
(`Derivative.Mirabolic.MapsShortExactIntertwiners`). It is
`Aubert.General.jacquetFunctor_mapsShortExactIntertwiners` for the semidirect
decomposition `Triple.isSemidirectDecomposition` of the block parabolic. The
required hypothesis, that every compact subset of the lifted radical lies in a
compact subgroup, is `kpParabolic_radical_isLimitOfCompactSubgroups`.

## Frobenius reciprocity

`kpNormalizedFrobenius σ D hn B ε X τ` is, for a genuine representation `X` of
the cover and a genuine representation `τ` of the covered block Levi, a linear
equivalence between

* the intertwiners from `X` to the normalized induction
  `(kpNormalizedInduction σ D hn ε B).obj τ`, and
* the intertwiners from the normalized Jacquet module
  `(kpNormalizedJacquet σ D hn ε B).obj X` to `τ`.

Construction. The lifted radical is unimodular
(`Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups`).
`normalizedInductionIso` of `ClosedSemidirect` identifies the normalized
induction of the triple with `Aubert.General.normalizedInductionFunctor` of the
semidirect decomposition; composing with this isomorphism gives the first
equivalence of intertwiner spaces. The second is the first adjointness
`Aubert.General.FirstAdjointness.equiv` for that decomposition.

## The inducing representation as a Jacquet quotient

`kpNormalizedJacquet_hasInducingQuotient`: let `X` and `τ` be irreducible and
genuine, and let `j` be an injective intertwiner from `X` to the normalized
induction of `τ`. Then `τ` is a quotient of the normalized Jacquet module of `X`
(`SmoothRep.IsQuotient`). Indeed `X` is nonzero, so `j ≠ 0` and its image under
`kpNormalizedFrobenius` is a nonzero intertwiner into the irreducible `τ`, hence
surjective.

## Source

The equivalence is the covering-group Frobenius reciprocity (5.4a) of Kaplan,
Lapid and Zou, Proposition 5.2(6), stated for products
`(π_1 × ... × π_k)_ω = i_β((π_1 ⊗ ... ⊗ π_k)_ω)`; here it is stated for an
arbitrary genuine representation of the covered block Levi. Exactness of
`i_β` is used in the proof of their Proposition 5.2(1).
E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087, §5.2, Proposition 5.2(1), (6)
and (5.4a), printed p. 1069.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
