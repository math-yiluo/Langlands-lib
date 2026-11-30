# Isotropy of simply connected E₆ over totally complex number fields

`numberFieldTotallyComplexTypeE6Isotropy` proves `NumberFieldTotallyComplexTypeE6IsotropyStatement` (module `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6Isotropy`) in every universe. Every affine locally finite-type simply connected absolutely almost-simple group over a totally complex number field whose actual Tits index is numbered by `CartanMatrix.E 6` has positive split rank. The statement covers both the inner and the outer forms.

## Arithmetic inputs

The proof assembles three results that are proved theorems in the Library, in the same way as `numberFieldTotallyComplexTypeE6Vanishing` (module `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6VanishingProof`) does.

- **Outer type A Hasse kernel.** `numberFieldUnitaryEmbeddingReduction` combines Landherr's theorem `numberFieldLandherr`, the local–global embedding theorem `numberFieldLocalGlobalEmbedding`, maximal étale conjugacy `maximalEtaleConjugacyOverField` and `numberFieldUnitaryEmbeddingClass` into `NumberFieldUnitaryEmbeddingStatement`. `numberFieldUnitaryNormTorusReduction` turns the almost-all, regular and local-neighbourhood embedding results and the auxiliary irreducible place `Langlands.Global.conjugateReciprocalIrreduciblePlace` into `NumberFieldUnitaryNormTorusStatement`. `numberFieldUnitaryNormReduction` gives the unitary norm theorem, and `numberFieldOuterTypeAHasse_of_unitaryPresentation` with `outerTypeAUnitaryAlgebraPresentation` gives `NumberFieldOuterTypeAHasseStatement`.
- **Trialitarian D₄ isotropy.** `totallyComplexQuasiSplitTrialitarianCocycleVanishing`, through `numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing` and `numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit`, gives isotropy of the trialitarian forms of D₄ over totally complex number fields.
- **Cyclotomic splitting.** `numberFieldTorusCocycleCyclotomicSplitting` splits torsion torus cocycles over cyclotomic towers.

`numberFieldTotallyComplexInnerTypeE6IsotropyReduction` turns these three inputs into `NumberFieldTotallyComplexInnerTypeE6IsotropyStatement`: isotropy under the additional hypothesis that the actual star action fixes every simple vertex.

## The outer case

Let `F`, `G`, `d` and `e` be as in the statement. If `d.StarIsTrivial`, the inner statement applies directly. Otherwise `numberFieldTotallyComplexOuterTypeE6IsotropyReduction` reduces isotropy of `G` over `F` to isotropy of its base change to the star field `K = d.starField`, the fixed field of the kernel of the star action. `typeE6OuterQuadraticStarField` shows that `K/F` is a quadratic extension and supplies actual Tits index data `p` of the base change `G_K`, a numbering `f` with Cartan matrix `CartanMatrix.E 6` and trivial star action of `p`. The field `K` is a number field, being finite over `F`, and is totally complex by Mathlib's `NumberField.isTotallyComplex_of_algebra`. The base change is affine and locally of finite type by stability under pullback, simply connected by `isSimplyConnectedFieldExtension`, and absolutely almost simple by `IsAbsolutelyAlmostSimple.baseChange_of_algebraicExtension`. The inner statement over `K` then gives isotropy of `G_K`.

## Source

Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), registered as `platonov-rapinchuk-1994-algebraic-groups-number-theory`: the E₆ case of Theorem 6.25 (printed p. 352), with the inner and outer arguments of Theorem 6.26 (printed pp. 352–356). The vanishing of the first Galois cohomology of the quasi-split group used there is the E₆ argument of §6.8: the reduction to cyclic extensions of prime degree on printed pp. 377–378, Theorem 6.29 and Proposition 6.22 on printed p. 378, and the case analysis through printed p. 385. The outer case uses the quadratic star field over which the group becomes inner, as in the outer part of the proof of Theorem 6.26.
