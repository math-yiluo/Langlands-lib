# The standard archimedean data of the block swap

In the global normalization of the intertwining operator for the interchange of two cuspidal
blocks (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1 and
§III.1, p. 650), the archimedean components of the two cuspidal representations enter in two
ways:

- as the representations on which the archimedean normalized operators act;
- through their Langlands parameters, which give the archimedean L- and ε-factors of the
  normalizing scalar.

This module supplies these data at all infinite places at once, for cuspidal realizations `T`
of `GL_{r+1}` and `T'` of `GL_{t+1}` over a number field `F` with compact adele quotient. At the
infinite places the second block is modelled on the contragredient realization
`dualRealization T'`.

The results are stated in the forms used by the global block-swap theorems in the Library: the
block models `IsBlockModel` of `jointBlockSwapFlatFactorization`, and the normalized
presentations `IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)`
of `blockSwapArchimedeanIntegral_eq_omittedScalar_mul`.

## The standard pair blocks

`standardPairBlocks bR bR' bC bC' hbC hbC' i` is the pair of blocks at the indexed infinite place
`i`:

- at a real place `v`, `realStandardPairBlocks r t (bR v) (bR' v)`, the real standard blocks
  of the real block lists `bR v` (size `r + 1`) and `bR' v` (size `t + 1`);
- at a complex place `v`, `complexStandardPairBlocks r t (bC v) (bC' v) (hbC v) (hbC' v)`, the
  complex standard blocks of the character lists `bC v` and `bC' v`. Their lengths are `r + 1`
  and `t + 1` by `hbC` and `hbC'`.

## Main theorem

`exists_standardBlockSwapArchimedeanData T T' aR aC`: for cuspidal realizations `T`, `T'` and
units `aR v ∈ ℝˣ`, `aC v ∈ ℂˣ` at the real and complex places, there exist the following data:

- `bR`, `bR'`, `bC`, `bC'` with length proofs `hbC`, `hbC'`, and `esR`, `esC`;
- linear equivalences `e₀ i` from the compact-finite vectors of the first standard block to
  `T.placeDensityModels.subspace i`, and `e₁ i` from those of the second standard block to
  `(dualRealization T').placeDensityModels.subspace i`;
- lists `dR v : Fin 2 → List RealBlock` and `dC v : Fin 2 → List ComplexCharacterData`;
- meromorphic families `P₀ i` and `P i` for the interchange `LocalJacquet.swapBlocks` of the
  standard pair blocks.

These data satisfy:

1. `bR v`, `bR' v`, `esR v` are real place parameters (`HasRealPlaceParameter`) of `T`,
   `dualRealization T'` and `T'` at `v`. Likewise `bC v`, `bC' v`, `esC v` are complex place
   parameters (`HasComplexPlaceParameter`).
2. `e₀ i` and `e₁ i` are block models (`IsBlockModel`): they intertwine the actions of the
   maximal compact subgroup and of the complexified Lie algebra on the standard blocks with the
   source actions of the place density models.
3. Every block of `standardPairBlocks … i` is irreducible and admissible, and every block of the
   permuted pair `permutedBlocks LocalJacquet.swapBlocks (standardPairBlocks … i)` has an
   admissible `(𝔤, K)`-module.
4. `P₀ i` and `P i` form a normalized presentation of the archimedean block-swap operator, with
   the parameters `standardPlaceParams dR dC i` (`dR v` at a real place, `dC v` at a complex
   place). The presentation is for the standard parameter system of the place and the unit
   `aR v` or `aC v`.
5. The archimedean pair L-factor products agree:
   `archimedeanPairProduct (dR · 0) ((dR · 1)^∨) (dC · 0) ((dC · 1)^∨)` equals
   `archimedeanPairProduct bR esR bC esC`. Here `^∨` is the dual of the parameter system
   (`realParameterSystem.dual`, `complexParameterSystem.dual`). The right side is the
   archimedean factor of the completed L-function `Λ(s, π × π')` of `T` and `T'` in the Library
   statement `CuspidalPairPoleStatement`, for the parameters `bR`, `esR`, `bC`, `esC`.

Item 5 lets a completed pair L-function built from the place parameters of `T` and `T'` be
used where the global block-swap theorems ask for one built from the presentation parameters
`dR`, `dC`. The theorem does not relate the ε-factors of `dR` to those of `bR` and `esR`.

### Proof

The proof chooses the data place by place.

- `CuspidalOperatorRealization.exists_realPlaceBlockModel` and
  `CuspidalOperatorRealization.exists_complexPlaceBlockModel`, applied to `T` and to
  `dualRealization T'`, give `bR`, `bR'`, `bC`, `bC'`, the equivalences, their compatibilities
  (item 2) and the parameter properties.
- `realCuspidalParameters` and `exists_cuspidalComplexPlaceParameter` give `esR`, `esC`.
- `dualRealization T'` realizes the contragredient of `T'` (the specification of
  `cuspidalContragredientExistence`). So `exists_realBlockSwapNormalizationData` and
  `exists_complexBlockSwapNormalizationData` apply at each place. They give the parameters
  `dR v`, `dC v`, the presentations (item 4), the equality of the real pair L-factor
  denominators, and the equality of the complex pair L-factors.
- Item 3 is `realStandardPairBlocks_isIrreducibleAdmissible` and
  `complexStandardPairBlocks_isIrreducibleAdmissible`. The permuted blocks are the same blocks
  in the other order.
- Item 5 follows factor by factor: `archimedeanPairProduct` involves only the denominators of
  the pair L-factors.
