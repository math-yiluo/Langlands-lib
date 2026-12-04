# Descent of the torus Moy–Prasad isomorphism to the base field

`minimalCongruentBaseMoyPrasad_of_cohomology_of_bijective` carries out the
torus descent at the end of the proof of KP Theorem 13.5.1 (1)
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023, printed p. 476).
An isomorphism `T(K)_r / T(K)_s ≅ 𝔱(K)_r / 𝔱(K)_s` over the maximal unramified
extension `K` commutes with `Gal(K/F)`, and every fixed class of either
quotient has a rational representative, so the isomorphism descends to
`S(F)_r / S(F)_s ≅ 𝔰_r / 𝔰_s`. The type of the theorem is
`MinimalCongruentBaseMoyPrasadDescentStatement`. It concludes
`MinimalCongruentBaseMoyPrasadStatement` from the following two hypotheses
in a common arbitrary universe.

- `MinimalCongruentCohomologyStatement` (module
  `Langlands.Geometry.Building.TorusFiltration.GaloisStatements`) states the
  Galois cohomology vanishing of corrected KP Corollary B.10.14. This proof
  uses its case `H¹(Gal(K/F), T(K)_s) = 0` at `s > 0`.
- `MinimalCongruentMoyPrasadBijectiveStatement` (module
  `Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements`) states
  bijectivity of the homomorphism of KP Proposition B.10.16.

## Setting

`F` is a nonarchimedean local field, `K = F^ur` (`inertiaFixedField F`) with
valuation ring `O` (`fixedFieldIntegers F`), `S` an `F`-torus with `S` and
`T = S_K = torusUnramifiedBaseChange F S` affine, and `hT = IsTorus.baseChange hS`.
`σ ∈ Aut(K/F)` acts on `T(K)` by `torusUnramifiedConjugate F S σ` (the same as
`rationalConjugate F K S.toGrp σ`) and on `Lie(T)` by `torusGenericLieConjugate F S σ`.
The point and Lie quotients over `K` are `minimalCongruentQuotient F T hT r s`
and `minimalCongruentLieQuotient F T hT r s`.

## Equivariance

`MinimalCongruentQuotientIsoGalois F S hS r s e` is the Galois equivariance of an
isomorphism `e : T(K)_r / T(K)_s ≃* Multiplicative (𝔱(K)_r / 𝔱(K)_s)`, in the
relational form used by `MinimalCongruentMoyPrasadGaloisStatement`. If `e` sends
the class of `g` to the class of `X`, then `σ g ∈ T(K)_r`, `σ X ∈ 𝔱(K)_r`, and
`e` sends the class of `σ g` to the class of `σ X`. The condition writes
`σ X` through `GenericLie.equiv` and `Lie.baseChangeGaloisEquiv`.
`torusGenericLieConjugate_apply` identifies this expression with
`torusGenericLieConjugate F S σ X` (`rfl`). `MinimalCongruentQuotientHomGalois`
is the same condition for a homomorphism. By
`minimalCongruentQuotientIsoGalois_of_apply`, an isomorphism that agrees with an
equivariant homomorphism is equivariant.

## The descent theorem

In `hasMoyPrasadQuotientIso_base_of_galois`, assume
`MinimalCongruentCohomologyStatement` and let `0 < r ≤ s`. If
`e : T(K)_r / T(K)_s ≅ 𝔱(K)_r / 𝔱(K)_s` is equivariant, then
`HasMoyPrasadQuotientIso (S(F)_r) (S(F)_s) (𝔰_r) (𝔰_s)`.

The proof applies `hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives`
to the following instance of the abstract descent lemma.

- the groups `H₁ = T(K)_r ⊇ H₂ = T(K)_s` and `g₁ = 𝔱(K)_r ⊇ g₂ = 𝔱(K)_s`
  (`minimalCongruentPoints_antitone`, `minimalCongruentLie_antitone`).
- the operators `σ ∈ Aut(K/F)`, acting by `torusUnramifiedConjugate` and
  `torusGenericLieConjugate`.
- the maps from the base field, the extension of points
  `torusUnramifiedExtend F S` and the base change of Lie algebras
  `torusBaseChangeLie F S`. The fixed-point identities are
  `torusUnramifiedConjugate_extend` (from
  `rationalConjugate_rationalExtend`) and
  `torusGenericLieConjugate_baseChangeMap`.
- `φ = minimalCongruentQuotientIsoHom`, the composite of the quotient map
  `minimalCongruentQuotientMk : T(K)_r → T(K)_r / T(K)_s` with `e`. It is
  surjective with kernel `T(K)_s` viewed as a subgroup of `T(K)_r`
  (`minimalCongruentQuotientIsoHom_surjective`,
  `ker_minimalCongruentQuotientIsoHom`, from the generic
  `surjective_mulEquiv_comp_mk'` and `ker_mulEquiv_comp_mk'`).
- `q = minimalCongruentLieQuotientMk : 𝔱(K)_r → 𝔱(K)_r / 𝔱(K)_s`, surjective
  with kernel `𝔱(K)_s` viewed as an additive subgroup of `𝔱(K)_r`
  (`minimalCongruentLieQuotientMk_surjective`,
  `minimalCongruentLieQuotientMk_eq_zero_iff`).
- `minimalCongruentQuotientIsoHom_galois`, which restates the equivariance
  of `e` as `MoyPrasadQuotientEquivariant` for `φ` and `q`.
- rational representatives of fixed point classes,
  `minimalCongruentPoints_fixedRepresentatives`, from
  `exists_mem_minimalCongruentPoints_mul_mem_range` (module
  `Langlands.Geometry.Building.TorusFiltration.GaloisFixedPoints`), which uses
  the cohomology statement at depth `s > 0`.
- rational representatives of fixed Lie classes,
  `minimalCongruentLie_fixedRepresentatives`, from
  `exists_mem_minimalCongruentLie_add_eq_baseChangeMap` (module
  `Langlands.Geometry.Building.TorusFiltration.GaloisFixedLie`), by additive
  coset descent.

The conclusion is the isomorphism for the inverse images
`S(F)_r = minimalCongruentBasePoints` and `𝔰_r = minimalCongruentBaseLie`.

## Equivariant isomorphisms over `K`

`exists_galois_quotientIso`. Assume `MinimalCongruentMoyPrasadBijectiveStatement`,
let `0 < r < s`, and assume one of the three conditions of KP §13.5. Then some
isomorphism `T(K)_r / T(K)_s ≅ 𝔱(K)_r / 𝔱(K)_s` is equivariant. The proof takes
one isomorphism for each condition.

1. If `S_K` is weakly induced and `s ≤ 2r`, take the weakly induced comparison
   `minimalCongruentMoyPrasadOfWeaklyInduced` (KP Proposition B.6.9), equivariant
   by `minimalCongruentMoyPrasadOfWeaklyInduced_galois` (module
   `Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasadGalois`).
   `weaklyInducedQuotientIso_galois` instantiates that theorem and expresses its
   conclusion as `MinimalCongruentQuotientIsoGalois`.
2. If `r = r₀ + n` and `s ≤ r₀ + 2n`, `one_le_and_le_add_floor_of_level` gives
   `1 ≤ r` and `s ≤ r + ⌊r⌋`, since `⌊r₀ + n⌋ = n`. In this range the
   homomorphism `minimalCongruentMoyPrasad` of KP Proposition B.10.16 is
   bijective by hypothesis. `minimalCongruentMoyPrasadIso` makes it an
   isomorphism (stated for any `K`-torus, with `minimalCongruentMoyPrasadIso_apply`).
   `exists_galois_quotientIso_of_bijective` proves equivariance using two results.
   - `minimalCongruentMoyPrasad_galois_of_conjugate_eq`, the integer-shift
     equivariance `minimalCongruentMoyPrasad_integer_galois` (module
     `Langlands.Geometry.Building.TorusFiltration.MoyPrasadIntegerGalois`) for the
     descent theorem `minimalCongruentUnramifiedDescentStatement`.
   - `minimalCongruentMoyPrasad_homGalois`, which restates it as
     `MinimalCongruentQuotientHomGalois`.
3. If `s ≤ 2r ≤ r + 1`, then `s ≤ r + 1`. `exists_galois_quotientIso_shallow`
   takes the equivariant isomorphism of the corrected KP Proposition B.10.17,
   `minimalCongruentMoyPrasad_shallow_galois` (module
   `Langlands.Geometry.Building.TorusFiltration.MoyPrasadShallowGalois`). That
   theorem uses `minimalCongruentUnramifiedDescentStatement`,
   `minimalCongruentKernelImage`, `minimalCongruentResiduePower` and
   `IntegralModel.congruenceModelLieLattice`. KP describe the comparison in
   Proposition B.10.17 as possibly non-functorial.

## The main theorem

For `r = s` both quotients are trivial (`hasMoyPrasadQuotientIso_self`). For `r < s`,
`exists_galois_quotientIso` gives an equivariant isomorphism over `K`, and
`hasMoyPrasadQuotientIso_base_of_galois` descends it.
