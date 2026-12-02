# Localization of the gamma order for two finite families of cuspidal pairs (statement)

Module `Langlands.Automorphic.Unramified.PairFamilyGammaOrderStatement`, namespace
`Langlands.Global.CuspidalPairFunctionalEquation`. It contains one definition and one
proposition definition, and no proof:

- `CofiniteSphericalPairFamilyMatching D η U`, the hypothesis of matching Euler factors;
- `PairFamilyGammaOrderStatement.{uF, uE, uV, uW, uJ, uI}`.

In words: let `E/F` be an extension of number fields. Let `(π_j, π'_j)`, `j ∈ J`, be finitely
many pairs of cuspidal automorphic representations of `GL_{r+1}(𝔸_F)` and `GL_{t+1}(𝔸_F)`, let
`η_j` be Hecke characters of `F` trivial at the infinite places, and let `(Π_i, Π'_i)`, `i ∈ I`,
be finitely many pairs of cuspidal automorphic representations of `GL_{m+1}(𝔸_E)` and
`GL_{n+1}(𝔸_E)`. Assume that at almost all finite places `v` of `F`

`∏_j L(z, (π_{j,v} ⊗ η_{j,v}) × π'_{j,v}) = ∏_{w | v} ∏_i L(z, Π_{i,w} × Π'_{i,w})`,

and the same for the contragredient pairs. Then at every finite place `v` of `F` and every
complex number `s`,

`Σ_j ord_s γ((π_{j,v} ⊗ η_{j,v}) × π'_{j,v}, ψ_v) = Σ_{w | v} Σ_i ord_s γ(Π_{i,w} × Π'_{i,w}, ψ_{E,w})`,

where `γ` is the local gamma factor of the pair as a function of the complex variable and
`ord_s` its order at `s` as a meromorphic function.

The case of one pair over `F` with the trivial character is the Library's theorem
`Langlands.Global.CuspidalPairFunctionalEquation.normTwistedPairGammaOrder` (module
`Langlands.Automorphic.Unramified.NormTwistedPairGammaOrder`). The statement is derived
content (see "Provenance").

## Setting and notation from the Library

- `F : Type uF`, `E : Type uE` are number fields with `[Algebra F E]` and compact adele
  quotients; `J : Type uJ` and `I : Type uI` are finite index types.
- `ψ`, `ψE` are unitary additive characters of the adele rings of `F` and `E`
  (`HarmonicAnalysis.UnitaryAdditiveCharacter`).
- `AutomorphicTwistSetup.{uF, uV} ψ r t` (module
  `Langlands.Automorphic.AssociatedGammaAutomorphicFamily`) is the data of a pair of cuspidal
  operator realizations `T` of `GL_{r+1}` and `T'` of `GL_{t+1}` over `F`, with contragredients,
  spectral presentations with irreducible admissible local components, local additive
  characters and self-dual measures that are the components of `ψ`, and archimedean
  parameters. For a Hecke character `χ` of `F`, `D.localFactors χ : AllPlaces F → LocalFactors`
  gives at a finite place `z` the L-factor, the dual L-factor and the epsilon factor of the
  pair of the local component of `T` at `z` twisted by `χ_z` with the local component of `T'`
  at `z`; at the infinite places the factors do not depend on `χ`
  (`AutomorphicTwistSetup.localFactors_inl`). `LocalFactors.gamma` is
  `ε(s) · L^∨(1 - s) / L(s)`.
- `D.HasEngineInputs` (module `Langlands.Global.Factors.CuspidalPairTwistEngineInputs`): for
  every Hecke character `χ` trivial at infinity, the Euler family `D.localFactors χ` has
  partial L-functions outside every sufficiently large finite set of places, with Euler
  products in a right half-plane and the functional equation. For pairs of equal rank the
  Library derives it from the equal-rank semi-local Rankin–Selberg equation
  (`equalRankTwistEngineInputs_of_semilocalEquation`, same module), and proves that equation
  (`equalSemilocalEquationFromOrdinaryTests`, module
  `Langlands.Global.RankinSelberg.EqualSemilocalEquationFromOrdinaryTests`, with the place
  tests supplied as in `Langlands.Automorphic.Unramified.cyclicWeakInductionSupercuspidal`).
- `χ.HasPrescribedInfinityComponent 1` (module `Langlands.Global.HeckeCharacter`): the
  restriction of `χ` to the infinite ideles is trivial.
- `D.SphericalAt v` (module `Langlands.Automorphic.Unramified.WeakInductionGoodPairTwist`):
  `v` is outside the exceptional sets of the four spectral presentations of the setup (the
  pair and its contragredient pair), so the four local components at `v` are unramified.
- `FinitePlacesAbove E v` (module `Langlands.Global.AdelicFunctoriality.Norm`) is the finite
  type of finite places of `E` above `v`, and
  `numberFieldProductFactors L (.inr v)` (module
  `Langlands.Global.Factors.NumberFieldEquationGrouping`) is the product of the local factors
  `L i (.inr w)` over `i` and over the places `w` above `v`
  (`numberFieldProductFactors_finite`).
- `meromorphicOrderAt f s` is Mathlib's order of `f` at `s`, with values in `WithTop ℤ`.

## Definition and statement

`CofiniteSphericalPairFamilyMatching D η U`, for `D : J → AutomorphicTwistSetup.{uF, uV} ψ r t`,
`η : J → HeckeCharacter F` and `U : I → AutomorphicTwistSetup.{uE, uW} ψE m n`: for all but
finitely many finite places `v` of `F`,

1. every `D j` is spherical at `v`;
2. every `U i` is spherical at every place `w` of `E` above `v`;
3. every place `w` above `v` has ramification index `1` over `F`;
4. for every `z : ℂ`, the product over `j` of `((D j).localFactors (η j) (.inr v)).lFactor z`
   equals `(numberFieldProductFactors (fun i => (U i).localFactors 1) (.inr v)).lFactor z`,
   and the same with `dualLFactor`.

It is `CofiniteSphericalPairMatching` of the module
`Langlands.Automorphic.Unramified.NormTwistedPairGammaOrder` with the single setup and trivial
twist over `F` replaced by a family of twisted setups.

`PairFamilyGammaOrderStatement`: for all `F`, `E`, `J`, `I`, `ψ`, `ψE`, `r`, `t`, `m`, `n`, `D`,
`η`, `U` as above, if

- every `D j` and every `U i` has the engine inputs,
- every `η j` is trivial at infinity,
- `CofiniteSphericalPairFamilyMatching D η U`,

then for every finite place `v` of `F` and every `s : ℂ`

`∑ j, meromorphicOrderAt ((D j).localFactors (η j) (.inr v)).gamma s =
 ∑ w : FinitePlacesAbove E v, ∑ i, meromorphicOrderAt ((U i).localFactors 1 (.inr w.1)).gamma s`.

Remarks on the form.

- The setups of one family have common ranks: `(r + 1, t + 1)` over `F` and `(m + 1, n + 1)`
  over `E`. The four ranks are otherwise unrelated in the statement; the matching hypothesis
  relates them in its uses.
- The family over `F` carries the characters `η j`, the family over `E` does not. A family of
  twists of one pair is the case of a constant `D`; a family of untwisted pairs is the case
  `η j = 1`. For `E = F` the statement compares two families of pairs over one field.
- No relation between `ψ` and `ψE` is assumed. The orders of the gamma factors do not depend
  on the additive characters, because the epsilon factors are analytic and nowhere zero.
- The statement is about orders at every complex point `s`, at every finite place `v`,
  including the places where the matching hypothesis fails.

## Why the statement is true

The argument is the two-twist comparison of Henniart and Herb, *Automorphic induction for
`GL(n)` (over local non-archimedean fields)*, Duke Math. J. 78 (1995), Lemma 8.13 and
§§8.14–8.16 (printed pp. 179–183), as the Library implements it in the proof of
`normTwistedPairGammaOrder` for one pair over `F`; the only change is that the Euler data
over `F` is the product over `j` of the Euler data of the pairs `D j` twisted by `η j χ`.

1. Let `A` be a finite set of finite places of `F` containing `v`, the places where the
   matching fails and the places where some `η j` is ramified. For a Hecke character `χ` of `F`
   trivial at infinity, the products of the global functional equations of the pairs `D j`
   twisted by `η j χ`, and of the pairs `U i` twisted by `χ ∘ N_{E/F}`, grouped along the
   restriction of places (`finiteEulerData_product_holds`, `numberFieldEquationGrouping`), are
   functional equations of two Euler data over the places of `F`.
2. Outside `A` the local L-factors and dual L-factors of the two data agree for every `χ`:
   if `χ` is unramified at the place, both sides of the matching are translated by the same
   spectral point, and if `χ` is ramified all factors are `1`
   (as in `weakInductionGoodPairTwist`). Hence the orders of the local gamma factors agree
   there, the epsilon factors being analytic and nowhere zero.
3. For each place `p` of `A` there is a depth beyond which every twist by a character `χ`
   with `χ_p` nontrivial on the principal units of that depth makes all local gamma factors
   at `p` and above `p` of order zero: `cuspidalPairRamifiedGammaOrder` for each pair, with
   `η_{j,p} χ_p` of the same conductor as `χ_p` once the depth exceeds the conductor of
   `η_{j,p}`, and `weakInductionNormTwistDepth` for the composition with the norm.
4. Choose `χ₁` trivial at infinity and of large depth at every place of `A`, and `χ₂` trivial
   at infinity, trivial at `v` and of large depth at the other places of `A`
   (`ramifiedTwistIsolation`). The comparison for `χ₁` identifies the orders of the two
   archimedean products, which do not depend on the character. The comparison for `χ₂` then
   leaves the place `v` (`twoTwistGammaOrderMatching`), where the local factors are those of
   the original data because `χ₂` is trivial at `v`.

## Provenance

This is derived content, formulated for this Library: the order form of the comparison of
local gamma factors in Henniart–Herb (1995), §8.16 (printed pp. 180–183; equations (13)–(19)
on pp. 182–183),
which there concerns one pair over the base field and the pairs of its automorphic induction
data over the extension, extended to finite products on both sides. The extension is used for
weak base change, where the Euler factors of the pair of two weak base changes over `E` are
the product over the characters `η` of `F` trivial on the norms from `E` of the Euler factors
of one pair twisted by `η` (Arthur–Clozel, *Simple algebras, base change, and the advanced
theory of the trace formula*, 1989, Chapter 3, Definition 1.1, printed p. 199, and the proof
of Theorem 3.1, printed p. 201).

## Use

For a cyclic extension `E/F` of prime degree, a place `v` of `F` with one place `w` above it,
cuspidal `π`, `π'` over `F` of equal rank and cuspidal weak base changes `Π`, `Π'` over `E`,
the statement gives

`Σ_η ord_s γ((π_v ⊗ η_v) × π'^∨_v) = ord_s γ(Π_w × Π'^∨_w)`,

the sum over the characters `η` trivial on the norms. When the local components are
supercuspidal with unitary central characters, the order at `s = 0` of the gamma factor of a
pair `ρ × ρ'^∨` is `1` if `ρ ≅ ρ'` and `0` otherwise, so the identity counts isomorphisms of
local components on both sides. This module contains neither these applications nor the local
criterion.
