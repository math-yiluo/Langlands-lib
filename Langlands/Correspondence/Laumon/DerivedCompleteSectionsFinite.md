# Finite generation of the cohomology of derived complete complexes: proof

The module `Langlands.Correspondence.Laumon.DerivedCompleteSectionsFinite` proves
`Langlands.Henniart.Laumon.DerivedCompleteSectionsFiniteStatement` (module
`Langlands.Correspondence.Laumon.DerivedCompleteSectionsFiniteStatement`), as
`Langlands.Henniart.Laumon.derivedCompleteSectionsFinite`: for a derived complete complex `Y` of
`𝒪_E`-module objects on `Z_proét` such that every `Hᵏ RΓ(Z, Y ⊗ᴸ 𝒪_E/ℓ^(m+1))` is finite, every
`Hⁿ RΓ(Z, Y)` is a finitely generated module over the global sections of `𝒪̲_E`.

The notation is that of the statement's page. `Λ_X[0]` is the regular module
`Mod.regular (condensedRingObj Λ X)` placed in degree zero, `red_m` the left derived extension of
scalars along `integersModPowReduction Z ℓ E.1 (m + 1)`, and `res_m` the termwise restriction of
scalars along the same map.

## Declarations

- `nonempty_homology_coefficientSections_addEquiv`: for a commutative condensed ring object `Λ`,
  a scheme `X`, a complex `V` of `Λ_X`-modules and an integer `n`, an additive isomorphism between
  `Hⁿ RΓ(X, V)` and the group of morphisms `Λ_X[0] ⟶ V[n]`.
- `finite_hom_singleRegular_shift`: if every `Hᵏ RΓ(X, V)` is finite, then every group of
  morphisms `Λ_X[0] ⟶ V[n]` is finite.
- `exists_eq_zsmul_of_comp_eq_zero`: in a pretriangulated category, let
  `A --k•𝟙--> A --g--> B --δ--> A[1]` be a distinguished triangle whose first morphism is
  multiplication by the integer `k`. A morphism `x : X ⟶ A` with `x ≫ g = 0` is `k' • z` for some
  `z : X ⟶ A`, where `k'` is any integer equal to `k`.
- `moduleFinite_homology_coefficientSections_of_derivedCompleteIntegers`: the theorem of the
  statement, with the hypotheses as explicit arguments.
- `derivedCompleteSectionsFinite : DerivedCompleteSectionsFiniteStatement`, which applies the
  previous theorem.

## Proofs

`nonempty_homology_coefficientSections_addEquiv`. The terminal sections
`condensedRingCoefficientSections Λ X` are `coyonedaSections` of the regular module, so their
underlying functor to abelian groups is `Hom(Mod.regular Λ_X, -)` by definition (the natural
isomorphism has identity components).
`Langlands.CategoryTheory.nonempty_homology_rightDerivedFunctor_addEquiv` applies.

`finite_hom_singleRegular_shift`. Transport finiteness along the additive isomorphism of the
previous theorem.

`exists_eq_zsmul_of_comp_eq_zero`. After substituting `k' = k`, applying `Hom(X, -)` to the
triangle gives an exact sequence at its second object, the target of `k • 𝟙 A`
(`Triangle.coyoneda_exact₂`). Since `x ≫ g = 0`, there is `z` with
`x = z ≫ (k • 𝟙 A) = k • z`.

`moduleFinite_homology_coefficientSections_of_derivedCompleteIntegers`. Write
`U = Λ_X[0]` for `Λ = 𝒪̲_E` and `X = Z`.

1. By `nonempty_homology_coefficientSections_addEquiv`, `Hⁿ RΓ(Z, Y)` is additively isomorphic
   to `Hom(U, Y[n])`, and through the shift equivalence by `-n` and `n`
   (`shiftEquiv'`, `Adjunction.homAddEquiv`) to `H = Hom(U[-n], Y)`.
2. For each `m`, the groups `Hom(U_m, (red_m Y)[j])` are finite by `finite_hom_singleRegular_shift`
   and the hypothesis, where `U_m` is the regular `(𝒪_E/ℓ^(m+1))_Z`-module in degree zero. By
   `finite_hom_shift_singleRegular_comap` (module `Langlands.Correspondence.Laumon.RegularHomComap`)
   the groups `Hom(U[b], res_m (red_m Y))` are finite for every integer `b`, in particular
   `Hom((U[-n])[1], res_m (red_m Y))` (using `shiftFunctorAdd` to identify `(U[-n])[1]` with
   `U[-n+1]`).
3. Let `φ : ℤ_ℓ → Γ 𝒪̲_E` be the composite of `padicIntToIntegers ℓ E.1` with the constant
   sections `padicIntegersConstRingHom ℓ E` (weil-conjectures). The criterion
   `Langlands.Algebra.finite_of_padicInt_of_addEquiv` (module
   `Langlands.Algebra.AdicFiniteGeneration`, the `ℓ`-adic form of Matsumura, *Commutative Ring
   Theory*, Theorem 8.4) reduces finite generation over `Γ 𝒪̲_E` to two properties of `H`.
4. Separatedness: an element of `H` divisible by every power of `ℓ` is zero. This is the
   weil-conjectures theorem `AlgebraicGeometry.ProEtale.eq_zero_of_forall_exists_eq_pow_zsmul`
   for `K = U[-n]` and `L = Y`, whose finiteness hypothesis is step 2 and whose completeness
   hypothesis is `derivedCompleteIntegers ℓ E.1 Z Y`.
5. Finitely many classes modulo `ℓ`: compose with the unit `Y ⟶ res_0 (red_0 Y)` of the derived
   adjunction `Mod.derivedExtendMapDerivedCategoryAdjunction`. This is a homomorphism from `H` to
   the group `Hom(U[-n], res_0 (red_0 Y))`, finite by step 2 with `b = -n`. Its kernel consists of
   multiples of `ℓ`: the weil-conjectures triangle `integersModPowReduction_distinguished` (for
   the exponent `1`) is `Y --ℓ--> Y --unit--> res_0 (red_0 Y) --> Y[1]`, and
   `exists_eq_zsmul_of_comp_eq_zero` applies. Then
   `Langlands.Algebra.exists_finite_cover_of_ker` gives a finite subset of `H` meeting every
   class modulo `ℓ`.

The equality and divisibility steps are done in the generic lemmas
`exists_eq_zsmul_of_comp_eq_zero` and `exists_finite_cover_of_ker` rather than by rewriting inside
the morphism groups of these derived categories, where elaboration of such rewrites exceeds the
default time limits.
