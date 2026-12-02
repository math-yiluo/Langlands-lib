# Unitary isobaric data have unlinked complex-place parameters (statement)

Module `Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement`, namespace
`Langlands.Automorphic`. It contains one proposition definition and no proof:
`IsobaricComplexParameterUnlinkedStatement.{uF}`.

In words: let `D = π_1 ⊞ ⋯ ⊞ π_b` be isobaric data over a number field `F` whose cuspidal
constituents `π_j` are unitary, and let `v` be a complex place of `F`. Collect the characters of
`ℂ^×` of the parameters of all `π_{j,v}` in one list. Then no two characters of this list are
linked in the sense of Tadić, whether they come from one constituent or from two.

## Setting and notation from the Library

- `IsobaricData F` (module `Langlands.Automorphic.IsobaricData`) is a finite multiset of
  cuspidal classes of positive rank over `F`. `D.IsUnitary` says that every constituent is
  unitarizable.
- `D.HasComplexPlaceParameter v ds` (module
  `Langlands.Automorphic.IsobaricComplexPlaceParameter`): there is an enumeration
  `σ_1, …, σ_b` of the constituents of `D` with multiplicity and lists `d_1, …, d_b` such that
  `σ_j` has the standard-module parameter `d_j` at `v` and `ds` is a permutation of the
  concatenation `d_1 ++ ⋯ ++ d_b`. A cuspidal class has the parameter `d` at `v` when the
  `U(n)`-finite functions of the principal series of `GL_n(ℂ)` attached to `d` embed
  equivariantly into its space, the action at `v` being read in the coordinate of `F_v ≅ ℂ`
  chosen by the Library (`OperatorRealization.HasComplexPlaceParameter`, module
  `Langlands.Automorphic.ArchimedeanPlaceParameter`).
- `IsComplexLinked` and `IsComplexUnlinked` (module
  `Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleSplit`): writing a
  character as `z ↦ z^x z̄^y` (`x = t + l/2`, `y = t − l/2` for the weight `l` and the exponent
  `t`), two characters are linked when `x − x'` and `y − y'` are integers `p`, `q` with
  `p q > 0`; a list is unlinked when no two of its members are linked.

## Statement

`IsobaricComplexParameterUnlinkedStatement`: for every number field `F` with compact adele
quotient, every `D : IsobaricData F`, every complex place `v` of `F` and every list `ds`, if
`D.IsUnitary` and `D.HasComplexPlaceParameter v ds`, then `IsComplexUnlinked ds`.

For a single constituent this says that the principal series of its parameter is
irreducible (Tadić 2009, §3); for two constituents it is a condition across them.

## Why the statement is true

The argument uses the regularity of archimedean pair L-factors of unitary cuspidal
representations, which the Library proves, and the parameter of the contragredient.

1. *Unitary central characters.* A unitarizable cuspidal realization has a unitary central
   character (`CuspidalOperatorRealization.hasUnitaryCentralCharacter_of_isUnitarizable`,
   module `Langlands.Automorphic.Unramified.CyclicPrimeSingletonBaseChange`). Each
   constituent has a contragredient cuspidal realization (`cuspidalContragredientExistence`),
   again with unitary central character.
2. *Contragredient parameters.* If a cuspidal realization has the parameter `d` at `v` and its
   contragredient has the parameter `dd` at `v`, then `dd` is a permutation of the list of the
   inverse characters of `d`: this is `ComplexPlaceContragredientParameterStatement` (module
   `Langlands.Global.RankinSelberg.ComplexPlaceFunctionalEquationReduction`), which the
   Library reduces to two premises (`complexPlaceContragredientParameterReduction`) and whose
   premises it proves (`complexPlaceParameterIrreducible`, `complexStandardPairingParameter`).
3. *Regularity.* For two cuspidal realizations `T`, `T'` with unitary central characters and
   parameters `ds`, `ds'` at `v`, the denominator of `complexPairLFactor ds ds'` has no zero in
   `Re s ≥ 1`: `cuspidalArchimedeanPairRegularity` (module
   `Langlands.Automorphic.CuspidalArchimedeanPairRegularityProof`). In other words the pair
   L-factor `L(s, π_v × π'_v)` has no pole in `Re s ≥ 1`.
4. *A linked pair gives a pole.* Let `χ` and `χ'` be characters of the parameters of two
   constituents `σ_i`, `σ_j` (possibly `i = j`, at different positions), and suppose they are
   linked: `χ χ'^{−1} = z^p z̄^q` with `p q > 0`. The pair factor of `σ_i` with the
   contragredient of `σ_j` contains the block `χ χ'^{−1}`, and that of `σ_j` with the
   contragredient of `σ_i` contains the block `χ' χ^{−1} = z^{−p} z̄^{−q}`. The L-factor of
   the character `z^a z̄^b` (`a − b` an integer) is `Γ_ℂ(s + max(a, b))`, with
   `Γ_ℂ(s) = 2 (2π)^{−s} Γ(s)` (`ComplexCharacterData.lFactor`, module
   `Langlands.LocalFactor.ArchimedeanAttachment`, is `Γ_ℂ(s + t + |l|/2)`; `complexLFactor`
   and `complexPairLFactor` take the product over the blocks, and their denominators are the
   reciprocals). Of the two blocks, the one with negative `a`
   and `b` has a pole at `s = −max(a, b) = min(|p|, |q|) ≥ 1`, which contradicts item 3.
5. Hence no two characters of `d_1 ++ ⋯ ++ d_b` are linked, and the same holds for its
   permutation `ds`, since `IsComplexLinked` is symmetric.

## Provenance

Derived content, formulated for this Library. The notion of linked characters and the
irreducibility criterion are Tadić's (M. Tadić, *`GL(n, ℂ)^` and `GL(n, ℝ)^`*, Contemporary
Mathematics 489, 2009, §3, p. 11, and Lemmas 3.2–3.3, pp. 12–13, page numbers of the author's
PDF). The derivation from the regularity of the pair L-factors in `Re s ≥ 1` is the one
sketched above; the regularity itself is the Library's theorem
`cuspidalArchimedeanPairRegularity`.

## Use

A premise, over the base field and over the extension, of
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement`,
where it allows `Langlands.Archimedean.ComplexUnlinkedParameterRecoveryStatement` to recover a
parameter from its two exponent multisets.
