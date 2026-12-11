# Normalized block swaps at the standard archimedean pair blocks

In the global normalization of the intertwining operator for the interchange of two cuspidal
blocks (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1 and
§III.1, p. 650), every infinite place contributes a local normalized operator `N(w, π_v, s)`.
At a place `v` this operator is the unnormalized intertwining operator divided by the normalizing
factor of §I.1. That factor is built from the L- and ε-factors of the pair of blocks, and at an
archimedean place these are computed from Langlands parameters of the blocks. Two facts about the
standard pair blocks of two cuspidal representations are needed in the global argument:

1. the normalizing factors do not depend on which Langlands parameters of the blocks are used;
2. the normalized operator is holomorphic at the parameters of interest, by the archimedean case
   of Mœglin–Waldspurger's Proposition I.10 (p. 639).

This module proves both for the standard pair blocks
`standardPairBlocks bR bR' bC bC' hbC hbC'` of the module
`GeneralLinearResidualBlockSwapStandardArchimedeanData`. Here `bR v`, `bC v` are place parameters
of a cuspidal realization `T₀` of `GL_{r+1}` and `bR' v`, `bC' v` are place parameters of a
cuspidal realization `T₁` of `GL_{t+1}`, over a number field `F`. The hypotheses `hR` and `hC`
state that these are place parameters: `T₀.realization.HasRealPlaceParameter v (bR v)`, and so on.

## The archimedean holomorphy condition

`IsArchimedeanBlockSwapNormalizedHolomorphicAt π a z` says that at every infinite place `i`
(indexed by `Index F`) the normalized operator of the interchange of the two blocks
(`LocalJacquet.swapBlocks`) of `π i` is holomorphic at `placeParameter r t z`. The operator is
taken for the standard parameter system `standardPlaceSystem i` and the additive character of the
unit `a i`. The predicate is `IsNormalizedHolomorphicAt` of
`Langlands.NormalizedIntertwining.Archimedean`. It refers to the operator itself and not to a
chosen presentation of it.

## Uniqueness of the normalizing factors

`standardPairBlocks_normalizingFactors_eq T₀ T₁ hR hC i a ds ds' hds hds'`: if `ds` and `ds'` are
two families of Langlands parameters of the standard pair blocks at the place `i`
(`IsBlockParameters`), then they give the same `normalizingNumerator` and the same
`normalizingDenominator` (for the unit `a`) of the interchange of the two blocks.

The proof splits by the type of the place.

- At a real place `v`, both blocks are irreducible and admissible
  (`CuspidalOperatorRealization.isIrreducibleAdmissible_realStandardBlock`) and generic
  (`isRealGeneric_of_hasRealPlaceParameter`). For a generic irreducible block, two Langlands
  parameters are permutations of each other (`realLanglandsParameter_perm_of_generic`). The real
  normalizing numerator and denominator are invariant under permuting the parameters of each
  block (`realPairFactors_perm`), so `normalizingFactors_eq_of_perm` gives the equalities.
- At a complex place `v`, the two blocks are irreducible and admissible
  (`GeneralLinearResidual.complexStandardPairBlocks_isIrreducibleAdmissible`), and
  `complex_normalizingFactors_eq` gives the equalities for any two parameter families of such
  blocks.

## Holomorphy

- `placeParameter_sub_re s`: the real part of
  `placeParameter r t s 0 - placeParameter r t s 1` is `Re s`. This follows from
  `placeParameter_sub`.
- `standardPairBlocks_normalizedHolomorphicAt hMW T₀ T₁ hT₀ hT₁ hR hC i`: assume
  `UnitaryHolomorphyStatement` (`hMW`), the archimedean form of Proposition I.10 for `ℝ` and `ℂ`,
  and assume that `T₀` and `T₁` have unitary central characters (`HasUnitaryCentralCharacter`).
  Then at the infinite place `i` there is `ε > 0` such that for every unit `a` and every `z` with
  `-ε < Re z`, the normalized operator of the interchange of the standard pair blocks is
  holomorphic at `placeParameter r t z`. The proof specializes the Library theorem
  `cuspidalArchimedeanBlockSwapHolomorphy` (module `CuspidalArchimedeanBlockSwapHolomorphyProof`)
  to the parameter `s = placeParameter r t z`. That theorem gives, at each real or complex
  place, a margin `ε > 0` with holomorphy wherever `Re(s 0 - s 1) > -ε`, and
  `placeParameter_sub_re` turns this condition into `-ε < Re z`.
- `standardPairBlocks_normalizedHolomorphicAt_of_nonneg hMW T₀ T₁ hT₀ hT₁ hR hC a hz`: under the
  same hypotheses, `IsArchimedeanBlockSwapNormalizedHolomorphicAt (standardPairBlocks …) a z`
  holds for every `z` with `0 ≤ Re z` and every family of units `a`. Indeed `-ε < 0 ≤ Re z` at
  every place.

The theorems after the definition assume that the adele quotient of `F` is compact
(`CompactSpace (AdeleQuotient F)`), as `cuspidalArchimedeanBlockSwapHolomorphy` does. This file
does not prove `UnitaryHolomorphyStatement`; the holomorphy theorems take it as the hypothesis
`hMW`.
