# Proof of the reduction of the archimedean segment realization

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReductionProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`.

## Main result

```lean
theorem segmentRealizationReduction : SegmentRealizationReductionStatement
```

`SegmentRealizationReductionStatement` (module `SegmentRealizationReduction`) is the implication
`RealLanglandsQuotientUniqueStatement.{0} → SegmentRealizationStatement`. The proof is
`segmentRealization_of_realLanglandsQuotientUnique hU = ⟨segmentRealizationFor_real_of_unique hU,
segmentRealizationFor_complex⟩`. It uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Uniqueness of real Langlands parameters

- `realLanglandsParameter_perm_of_unique`: from `RealLanglandsQuotientUniqueStatement.{0}`, two
  real Langlands parameters (`IsRealLanglandsParameter`) of an irreducible admissible block are
  permutations of each other. The statement is applied to `b.KFinite` with `b.gkRep`,
  `b.gkLie` (`isRealGKModule_kFinite`).
- `realStandard_bijective_of_generic`, `realLanglandsParameter_perm_of_generic`: for a generic
  irreducible admissible block (`IsRealGenericGKModule`) this holds without hypothesis. Both
  standard modules map injectively (`realGenericLanglandsQuotientInjective`) and onto the block,
  so they are irreducible and isomorphic. Isomorphic irreducible real standard modules have
  permuted parameters (`realStandardEllipticCartanReduction` with
  `RealStandardEllipticCartan.realStandardEllipticCartanComparison`). This follows the proof of
  `realLanglandsParameter_perm_of_tempered`.
- `realLanglandsParameter_perm_of_temperedBlock`: for a tempered block (`IsTemperedBlock`), both
  parameters are permutations of a parameter with zero real exponents
  (`realLanglandsParameter_perm_of_tempered`).

## The realization

- `realPairFactors_perm`, `complexPairFactors_perm`: the pair factors of `realParameterSystem`
  and `complexParameterSystem` do not depend on the order of the blocks
  (`realPairLFactor_perm`, `realPairEpsilon_perm`, `complexPairLFactor_perm`,
  `complexPairEpsilon_perm`). The `ε`-factors are entire (`realPairEpsilon_differentiable`,
  `complexPairEpsilon_differentiable`).
- `segmentRealizationFor_complex : SegmentRealizationFor ℂ complexParameterSystem`, from
  `segmentRealizationFor_of_perm` and `complexLanglandsParameter_perm`.
- `segmentRealizationWith_real_generic`, `segmentRealizationWith_real_tempered`: the realization
  over `ℝ` for generic blocks (`realParameterSystem.IsGeneric`) and for tempered blocks
  (`IsTemperedBlock realParameterSystem`), from `segmentRealizationWith_of_perm`.
- `segmentRealizationFor_real_of_unique`: `SegmentRealizationFor ℝ realParameterSystem` from
  `RealLanglandsQuotientUniqueStatement.{0}`.

## Source

Mœglin–Waldspurger (1989), §I.8, p. 633, and §I.11, p. 640, for the realization. Knapp,
*Local Langlands correspondence: the archimedean case* (1994), Theorem 1 (c), p. 400 (`GL_n(ℝ)`),
and Theorem 4 (c), p. 405 (`GL_n(ℂ)`), for the uniqueness of Langlands parameters.
