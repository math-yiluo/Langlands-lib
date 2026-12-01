# Rank-one realizations at a Hecke-family Euler endpoint

The module `Langlands.Automorphic.Unramified.IsobaricHeckeRankOneRecovery`
collects the facts about the automorphic `GL(1)` realizations of Hecke
characters needed to compare isobaric data at a Hecke-family Euler endpoint
(`IsobaricData.HasHeckeFamily`) with the family itself. It assumes no
constituent recovery: the results are stated so that a recovery theorem
over any class of number fields can be applied to them. They are internal
helper results, derived from the Library modules named below, and cite no
source of their own.

Throughout, `F` is a number field with `[CompactSpace (AdeleQuotient F)]`,
`χ` is a Hecke character of `F`, and `v` is a complex place of `F`.

## Definitions (namespace `RankOneHecke`)

- `cuspidalClass χ : PositiveRankCuspidalClass F` is the mixed-rank class
  `PositiveRankCuspidalClass.ofFixedRank (cuspidal χ).isoClass` of the
  realization `RankOneHecke.cuspidal χ` (module
  `Langlands.Automorphic.RankOneHeckeRealization`): the constant cusp line
  of `GL_1` multiplied by `χ ∘ det`. Its rank is `1`
  (`rank_cuspidalClass`, by `rfl`).
- `cuspidalSystem χ` is the spectral system of the twisted constant
  presentation `RankOneHecke.presentation χ`, typed with the rank of
  `cuspidalClass χ`. The universe `uV` of the presentation is explicit.

## Results

- `RankOneHecke.cuspidalClass_hasSpectralSystem`: `cuspidalSystem χ` is
  attached to `cuspidalClass χ` in the sense of
  `PositiveRankCuspidalClass.HasSpectralSystem`. The witness is the pair
  `(cuspidal χ, presentation χ)`.
- `RankOneHecke.cuspidalSystem_eulerPolynomial`: outside its exceptional
  set, the Euler polynomial of `cuspidalSystem χ` at a finite place `v` is
  `1 - C (χ_v(ϖ)) * X`. Here `ϖ` is the uniformizer `uniformizerUnit` of the
  canonical `p`-adic package `CompletionPadic.padicField v`. This is
  `RankOneHecke.presentation_eulerPolynomial`, since
  `finiteUniformizerValue` is by definition this value.
- `RankOneHecke.cuspidalClass_hasComplexPlaceParameter_iff`: if
  `χ.HasComplexPlaceParameter v d`, then `cuspidalClass χ` has the
  parameter list `ds` at `v` exactly when `ds = [d]`. The list `[d]` is a
  parameter by `RankOneHecke.cuspidal_hasComplexPlaceParameter`. Any other
  parameter list is a permutation of it by
  `PositiveRankCuspidalClass.complexPlaceParameters_perm` (module
  `Langlands.Automorphic.CuspidalComplexPlaceParameterUniqueness`), and a
  permutation of a singleton is that singleton (`List.perm_singleton`).
- `HeckeCharacterParameter.eq_of_hasComplexPlaceParameter`: the parameter
  of `χ` at `v` is unique. If `χ` has the parameters `d` and `d'`, then
  `cuspidalClass χ` has the parameter `[d]`, so `[d] = [d']` by the
  previous result.
- `HeckeCharacterParameter.familyHasComplexPlaceParameter_iff`: if
  `d i` is a parameter of `μ i` at `v` for every member of a family
  `μ : Fin n → HeckeCharacter F`, then
  `HeckeCharacter.FamilyHasComplexPlaceParameter μ v ds` holds exactly when
  `ds` is a permutation of `List.ofFn d`. By uniqueness, the data of any
  witness are the `d i`.
- `IsobaricData.hasComplexPlaceParameter_iff_of_eq_map`: if the isobaric
  data `D` are the multiset `Finset.univ.val.map (fun i => cuspidalClass (μ i))`,
  then for every list `ds`, `D.HasComplexPlaceParameter v ds` holds exactly
  when `HeckeCharacter.FamilyHasComplexPlaceParameter μ v ds` does.
- `IsobaricData.HasHeckeFamily.exists_sameEulerPolynomials_rankOne`: if
  `D.HasHeckeFamily μ`, there are an enumeration `σ : Fin k → PositiveRankCuspidalClass F`
  of the constituents of `D` with multiplicities and spectral systems `t j`
  attached to the `σ j`, such that `SpectralSystem.finiteSum t` and
  `SpectralSystem.finiteSum (fun i => cuspidalSystem (μ i))` have the same
  Euler polynomials outside a finite set. These are exactly the hypotheses
  of the Euler-polynomial constituent recovery statements
  (`CuspidalEulerConstituentRecoveryStatement` and its totally complex
  form) for the two families `σ` and `fun i => cuspidalClass (μ i)`.

## Proofs

*Parameters of the isobaric data.* Choose a parameter `d i` of each
`μ i` at `v` by `ComplexPlaceHeckeTwist.exists_hasComplexPlaceParameter`.
By `familyHasComplexPlaceParameter_iff`, the right-hand side of the
equivalence is that `ds` is a permutation of `List.ofFn d`. Define a
parameter list `P x` for every positive-rank cuspidal class `x`: a chosen
parameter list of `x` at `v` if one exists, and `[]` otherwise. By
`cuspidalClass_hasComplexPlaceParameter_iff`, `P (cuspidalClass (μ i)) = [d i]`.
Two private list lemmas are used. The concatenation of the lists `P (τ j)`
over an enumeration `τ` is, as a multiset, `(Finset.univ.val.map τ).bind P`
(`Fin.univ_val_map`, `Multiset.coe_bind`, `List.map_ofFn`). Concatenating
the singletons `[d i]` gives `List.ofFn d` (induction on `n`). Applied to the
enumeration `fun i => cuspidalClass (μ i)`, they show that the multiset of
`List.ofFn d` is `D.bind P`.

- Forward direction. A witness consists of an enumeration `τ` of `D`,
  parameter lists `e j` of the classes `τ j` and a permutation from `ds` to
  the concatenation of the `e j`. Every `τ j` lies in `D`, so it equals some
  `cuspidalClass (μ i)` (`Multiset.mem_map`). Then
  `e j = [d i] = P (τ j)` by `cuspidalClass_hasComplexPlaceParameter_iff`.
  Hence the concatenation of the `e j` has the multiset `D.bind P`, which is
  the multiset of `List.ofFn d`. `Multiset.coe_eq_coe` turns this equality
  into a permutation.
- Reverse direction. Take the enumeration `fun i => cuspidalClass (μ i)`,
  the lists `[d i]` (parameters by
  `RankOneHecke.cuspidal_hasComplexPlaceParameter`) and the given
  permutation, after rewriting the concatenation of singletons.

The argument does not identify the enumeration `τ` with the family `μ`.
Two members `μ i` and `μ i'` with the same class have the same parameter,
and the function `P` on classes absorbs such coincidences.

*Euler polynomials.* Unfold `HasHeckeFamily` into its rank equality, its
attached system `s` with the enumeration `σ`, attached systems `t` and the
comparison of `SpectralSystem.finiteSum t` with `s`, and its finite set `S`
with the Euler identity. It remains to compare `s` with the sum of the
rank-one systems at every finite place `v` outside `S`. The canonical
uniformizer of `CompletionPadic.padicField v` has valuation `exp (-1)`
(`CompletionPadic.valued_uniformizerUnit_padicFieldAt v rfl`), so the Euler
identity of `HasHeckeFamily` applies to it. The Euler polynomial of `s` at
`v` is then the product over `i` of `1 - C ((μ i)_v(ϖ)) * X`. By
`SpectralSystem.finiteSum_eulerPolynomial` and
`cuspidalSystem_eulerPolynomial`, this is the Euler polynomial of the finite
sum of the rank-one systems. Transitivity of `SameEulerPolynomials` with
the comparison of `finiteSum t` and `s` concludes. The unramifiedness
clause of `HasHeckeFamily` is not used.
