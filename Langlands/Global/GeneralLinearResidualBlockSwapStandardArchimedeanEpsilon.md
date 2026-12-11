# Archimedean epsilon factors of the block-swap presentation parameters

Module: `Langlands.Global.GeneralLinearResidualBlockSwapStandardArchimedeanEpsilon`.

At the infinite places the two-block swap of cuspidal realizations `T` of `GL_(r+1)` and
`T'` of `GL_(t+1)` is modelled by the standard pair blocks of
`Langlands.Global.GeneralLinearResidualBlockSwapStandardArchimedeanData`. These are the standard
blocks of place parameters `bR v`, `bC v` of `T` and `bR' v`, `bC' v` of `dualRealization T'`.
The normalized presentations of the archimedean operators use Langlands parameters `dR v`,
`dC v` of these blocks, and the completed normalization of the global operator uses the
archimedean pair epsilon factors of `(dR v 0, (dR v 1)^∨)` and `(dC v 0, (dC v 1)^∨)`. The
completed Rankin–Selberg functional equation of the Library
(`CuspidalPairGlobalFunctionalEquationStatement`) uses instead the epsilon factors of the
place parameters `(bR v, esR v)`, `(bC v, esC v)` of `T` and `T'`. This module proves that the
two agree. The Library already identifies the pair L-factor denominators
(`exists_realBlockSwapNormalizationData`, `exists_complexBlockSwapNormalizationData`). For the
epsilon factors it identifies them at complex places only.

## Local statements

- `realPairEpsilon_of_isRealLanglandsParameter`: if the real standard module of `ds` (of rank
  `n`) is irreducible and `es` is a Langlands parameter of its block `realStandardBlock n ds`,
  then `es` and `ds` have the same real pair epsilon factor against every real block list
  `xs`, in either slot. The Library's `exists_bijective_of_isRealLanglandsParameter` gives a
  bijective intertwiner from the module of `es` to that of `ds`. It is nonzero because the
  target is nontrivial, and `realStandardIntertwinerPairEpsilon` applies.
- `realPairEpsilon_dual_of_pairing`: if the irreducible real standard modules of `es` and
  `dds` carry a nonzero invariant pairing `P` and `ps` is a Langlands parameter of the block of
  `dds`, then `realPairEpsilon xs (ps.map dualBlock) = realPairEpsilon xs es`. The proof is
  that of the Library's `realPairLFactor_dual_denominator_of_pairing`: composing `P` with the
  bijective intertwiner from the module of `ps` to that of `dds` gives a nonzero invariant
  pairing between the modules of `ps` and `es`, and `realStandardPairingPairEpsilon` applies.
- `realBlockSwapPairEpsilon_eq`: at a real place `v`, let `ds`, `dds`, `es` be place
  parameters of `T`, `Td`, `T'` with `Td` contragredient to `T'`, and let `ps` be Langlands
  parameters of the two real standard blocks of `ds` and `dds` (`IsBlockParameters`). Then
  `realPairEpsilon (ps 0) ((ps 1).map dualBlock) = realPairEpsilon ds es` for every unit `a`,
  scale `c > 0` and `s`. The left slot is the first local statement for `ps 0`. The right slot is
  the second, with the invariant pairing between the modules of `es` and `dds` given by the
  Library's `RealPlaceContragredient.exists_realStandardInvariantPairing`.
- `complexBlockSwapPairEpsilon_eq`: the same at a complex place, with
  `ComplexCharacterData.inverse` as the dual. Langlands parameters of an irreducible complex
  standard block are permutations of its list (`perm_of_isComplexLanglandsParameter`), and
  `dds` is a permutation of `es.map inv` (`complexPlaceContragredientParameter`). The Library's
  `complexPairEpsilon_perm` concludes, as in the proof of
  `exists_complexBlockSwapNormalizationData`.

## Global statements

`blockSwapArchimedeanEpsilon dR dC aR aC` is the archimedean pair epsilon product
`archimedeanPairEpsilonProduct` of the two-block parameters, namely of
`(dR v 0, (dR v 1).map dual)` at real places and `(dC v 0, (dC v 1).map dual)` at complex
places, with the self-dual scales `sqrt |aR v|` and `|aC v|`.

- `blockSwapArchimedeanEpsilon_eq`: let `bR`, `bC` be place parameters of `T`, `bR'`, `bC'`
  of `dualRealization T'` and `esR`, `esC` of `T'`, and let `dR`, `dC` satisfy
  `IsBlockParameters` for the standard pair blocks at every infinite place. Then
  `blockSwapArchimedeanEpsilon dR dC aR aC = archimedeanPairEpsilonProduct bR esR bC esC aR aC`.
  The proof is the two place statements, with the contragredience of `dualRealization T'` and
  `T'` from `cuspidalContragredientExistence`.
- `completedPairEpsilonProduct_blockSwap_eq`: under the same hypotheses, for every finite
  factor choice `e` and finite set `S`, the completed epsilon product
  `completedPairEpsilonProduct e S` of the presentation parameters equals that of
  `(bR, esR)`, `(bC, esC)`.

These hypotheses are part of the conclusions of
`exists_standardBlockSwapArchimedeanData`: the place parameter conditions directly, and
`IsBlockParameters` as the first component of `IsNormalizedPresentationWith`.

In the theory of archimedean local factors this says that the Rankin–Selberg epsilon factor
of a pair depends only on the isomorphism classes of the two irreducible representations, and
that the dual blocks of a Langlands parameter of the contragredient give the epsilon factor of
the contragredient. The epsilon factor of the normalizing scalar in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (`moeglin-waldspurger-1989-residual-spectrum`), §III.1, is
therefore the epsilon factor of the global functional equation. The provenance is
internal: the proofs combine the Library's real standard module lemmas with
`Langlands.Global.RankinSelberg.RealStandardPairEpsilon`.
