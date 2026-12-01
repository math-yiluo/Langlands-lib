# Proof of the totally complex Hecke-family complex-place parameter comparison

The module `Langlands.Automorphic.Unramified.IsobaricHeckeComplexPlaceParameterTCProof`
proves `Langlands.Automorphic.Unramified.IsobaricHeckeComplexPlaceParameterTCStatement`
(module `Langlands.Global.Arithmetic.HarrisProposition48ChildComplexParametersStatement`)
as the theorem `isobaricHeckeComplexPlaceParameterTC`. The theorem has the
universe levels `uF uV` of the statement and no hypotheses beyond those of
the statement.

## The statement

Assume `CuspidalEulerConstituentRecoveryTCStatement.{uF, uV}`. Let `F` be a
totally complex number field with `[CompactSpace (AdeleQuotient F)]`, `A`
isobaric data over `F` and `χ : Fin n → HeckeCharacter F` with
`A.HasHeckeFamily χ`. Then for every complex place `v` and every list `ds`
of `ComplexCharacterData`, `A.HasComplexPlaceParameter v ds` holds exactly
when `HeckeCharacter.FamilyHasComplexPlaceParameter χ v ds` does.

## Proof

The proof uses the results of the module
`Langlands.Automorphic.Unramified.IsobaricHeckeRankOneRecovery`.

1. *Euler polynomials.* `HasHeckeFamily.exists_sameEulerPolynomials_rankOne`
   gives an enumeration `σ : Fin k → PositiveRankCuspidalClass F` of the
   constituents of `A`, with multiplicities, and attached spectral systems
   `t j` of the `σ j`. Outside a finite set, `SpectralSystem.finiteSum t`
   has the Euler polynomials of the finite sum of the systems
   `RankOneHecke.cuspidalSystem (χ i)`. The comparison is made at the
   canonical uniformizer of each completion outside the endpoint's finite
   set.
2. *Constituent recovery.* The systems `cuspidalSystem (χ i)` are attached
   to the rank-one classes `RankOneHecke.cuspidalClass (χ i)`, the
   `GL(1)` realizations of the `χ i`
   (`RankOneHecke.cuspidalClass_hasSpectralSystem`). The recovery premise,
   applied over the totally complex field `F` to the families `σ` and
   `fun i => cuspidalClass (χ i)`, gives a bijection `e : Fin k ≃ Fin n`
   with `σ j = cuspidalClass (χ (e j))` for every `j`.
3. *The multiset of constituents.* Reindexing by `e`
   (`Multiset.map_univ_val_equiv`, `Multiset.map_map`) shows that `A`,
   which is `Finset.univ.val.map σ`, equals
   `Finset.univ.val.map (fun i => cuspidalClass (χ i))`.
4. *Parameters.* `IsobaricData.hasComplexPlaceParameter_iff_of_eq_map`
   gives the equivalence for data of this form. The parameter lists of
   `cuspidalClass (χ i)` at `v` are exactly `[d]` for the parameter `d` of
   `χ i`. This combines `RankOneHecke.cuspidal_hasComplexPlaceParameter`
   with the uniqueness up to permutation of complex parameters of cuspidal
   classes (`PositiveRankCuspidalClass.complexPlaceParameters_perm`).
   Every Hecke character has a parameter at `v`
   (`ComplexPlaceHeckeTwist.exists_hasComplexPlaceParameter`). Both
   predicates then hold exactly for the permutations of the list of these
   parameters.

Total complexness of `F` is used only to apply the recovery premise. The
rest of the argument holds over any number field. Applied with
`CuspidalEulerConstituentRecoveryStatement` in place of its totally complex
form, the same steps prove the unrestricted
`IsobaricHeckeComplexPlaceParameterStatement`. This module does not state
that result.

## Sources

The comparison is the derived interface described in the Markdown of
`Langlands.Global.Arithmetic.HarrisProposition48ChildComplexParametersStatement`,
the totally complex form of
`IsobaricHeckeComplexPlaceParameterStatement`. The proof implements its
outline: realize each Hecke character on the `GL(1)` cusp line, compare
Euler polynomials, recover the constituents with multiplicities and read off
the complex parameters.

The recovery premise is the totally complex form of the Euler-polynomial
recovery step that the Markdown of
`Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement`
attributes to H. Jacquet and J. A. Shalika, *On Euler Products and the
Classification of Automorphic Forms II*, Amer. J. Math. 103 (1981),
`jacquet-shalika-1981-euler-ii`, Theorem 4.4 and its multiplicity-recovery
proof, printed p. 809. The proof takes it as a hypothesis and does not prove
it. The uniqueness of complex parameters of cuspidal classes is
`PositiveRankCuspidalClass.complexPlaceParameters_perm`; its Markdown
gives its sources (Flath 1979, Theorem 1; Knapp 1994, Theorem 4).
