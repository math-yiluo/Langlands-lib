# Finite generation of the cohomology of derived complete complexes

The module `Langlands.Correspondence.Laumon.DerivedCompleteSectionsFiniteStatement` defines one
proposition, `Langlands.Henniart.Laumon.DerivedCompleteSectionsFiniteStatement`. It states the
proposition and does not prove it.

## Notation

`ℓ` is a prime and `E` a finite extension of `ℚ_ℓ` inside `ℚ̄_ℓ`
(`PadicAlgCl.FiniteIntermediateField ℓ`), with ring of integers `𝒪_E`. For a scheme `Z`,
`𝒪_{E,Z}` is the coefficient ring object `condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Z`
on `Z_proét`, and `(𝒪_E/ℓ^(m+1))_Z` is
`condensedRingObj (Profinite.integersModPowRingObj ℓ E.1 (m + 1)) Z`. The functors below are the
weil-conjectures ones.

- `RΓ(Z, -)` is the right derived functor of the terminal sections
  `condensedRingCoefficientSections Λ Z`, from complexes of `Λ_Z`-module objects to complexes of
  modules over the global sections `MonObj.Γ Λ`; `Hⁿ` is
  `DerivedCategory.homologyFunctor _ n`.
- `- ⊗ᴸ 𝒪_E/ℓ^(m+1)` is the left derived functor of the extension of scalars along the reduction
  `integersModPowReduction Z ℓ E.1 (m + 1) : 𝒪_{E,Z} ⟶ (𝒪_E/ℓ^(m+1))_Z`.
- `derivedCompleteIntegers ℓ E.1 Z` is derived completeness: every morphism into the complex
  from a complex whose derived reduction to the residue field of `𝒪_E` vanishes is zero.

## The proposition

`DerivedCompleteSectionsFiniteStatement` (in universe `u`): for every prime `ℓ`, every `E`,
every scheme `Z : Scheme.{u}` and every complex `Y` of `𝒪_{E,Z}`-module objects in the derived
category, if

- `Y` is derived complete (`derivedCompleteIntegers ℓ E.1 Z Y`), and
- for every `m : ℕ` and every `k : ℤ` the group `Hᵏ RΓ(Z, Y ⊗ᴸ 𝒪_E/ℓ^(m+1))` is finite,

then for every `n : ℤ` the group `Hⁿ RΓ(Z, Y)` is a finitely generated module over
`MonObj.Γ (Profinite.padicIntegersRingObj ℓ E.1)`, the global sections of the condensed ring
`𝒪̲_E`.

## Provenance

This is derived content. The page of `Langlands.Correspondence.Laumon.NearbyCycleContinuity`
describes the derivation of finite generation of the integral stalks from the finite levels:
the integral stalk is derived complete, the cohomology groups of its reductions are finite, and
lifting generators of its quotient by a uniformizer and approximating successively gives finite
generation over `𝒪_E`. `DerivedCompleteSectionsFiniteStatement` is that step, for any derived
complete complex on any scheme. The argument it records:

- `Hⁿ RΓ(Z, Y)` is the group of morphisms from the regular module in degree zero to the shift
  `Y[n]` in the derived category of `𝒪_{E,Z}`-module objects.
- It is separated for the `ℓ`-adic topology. A morphism `K ⟶ L` into a derived complete complex
  `L` that is divisible by every power of `ℓ` is zero, provided the groups of morphisms from
  `K[1]` to the reductions `L ⊗ᴸ 𝒪_E/ℓ^(m+1)` are finite for all `m` (weil-conjectures,
  `AlgebraicGeometry.ProEtale.eq_zero_of_forall_exists_eq_pow_zsmul`). For `K` the regular
  module in degree `-n` and `L = Y`, these groups are, through the adjunction between extension
  and restriction of scalars, cohomology groups of `RΓ(Z, Y ⊗ᴸ 𝒪_E/ℓ^(m+1))`, finite by the
  second hypothesis.
- Its quotient by `ℓ` embeds into `Hⁿ RΓ(Z, Y ⊗ᴸ 𝒪_E/ℓ)`, by the long exact sequence of the
  distinguished triangle `Y --ℓ--> Y ⟶ Y ⊗ᴸ 𝒪_E/ℓ ⟶ Y[1]`, so it is finite.
- Over the `ℓ`-adically complete ring `ℤ_ℓ`, a separated module whose quotient by `ℓ` is finitely
  generated is finitely generated: Matsumura, *Commutative Ring Theory*, Theorem 8.4, p. 58. A
  module over `Γ 𝒪̲_E` that is finitely generated over `ℤ_ℓ`, through a ring homomorphism
  `ℤ_ℓ → Γ 𝒪̲_E`, is finitely generated over `Γ 𝒪̲_E`.
