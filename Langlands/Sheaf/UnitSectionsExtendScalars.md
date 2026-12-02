# Sections over the unit commute with extension of scalars

Module `Langlands.Sheaf.UnitSectionsExtendScalars`, namespace
`Langlands.Sheaf.UnitSectionsExtendScalars`.

This module proves a categorical criterion: the sections over the unit of an extension of scalars
of module objects are the extension of scalars of the sections. It is the abstract input of
`Langlands.Sheaf.pointSectionsExtendScalars` (module
`Langlands.Sheaf.PointSectionsExtendScalarsProof`).

## Setting

`C` is a braided monoidal abelian category, with `MonoidalPreadditive C`, whose tensor product
preserves in each variable the colimits indexed by categories in `Type`
(`PreservesColimitsOfSize.{0, 0}` for `tensorLeft X` and `tensorRight X`). `χ : R ⟶ S` is a
morphism of commutative monoids in `C` (`IsMonHom χ`), and `Mod.extendScalars χ` is the extension
of scalars `M ↦ S ⊗_R M` of weil-conjectures, the coequalizer of the two actions of `R` on
`S ⊗ M`.

`A` and `B` are commutative rings with ring maps `c₁ : A →+* (End (regular R))ᵐᵒᵖ`,
`c₂ : B →+* (End (regular S))ᵐᵒᵖ` and `f : A →+* B`. The sections `Hom(R, M)` of an `R`-module
form an `A`-module (`coyonedaSections c₁`), those of an `S`-module an `B`-module. Given an
identification `e` of the extension of scalars of the regular module with `S`, compatible with
`c₁`, `c₂` and `f` (`hH`), weil-conjectures defines the comparison
`coyonedaSectionsExtendScalarsComparison f c₁ c₂ H e hH`,
`B ⊗_A Hom(R, M) ⟶ Hom(S, H M)`, `b ⊗ m ↦ b • (e⁻¹ ≫ H m)`, for an additive functor `H`.

## Statements

- `isIso_comparison_app χ f c₁ hH hc₂ hμ hc₁ M`: let the unit `𝟙_ C` be projective, and suppose
  - `hμ`: for all `X`, `Y` the map `tensorSectionsMap X Y :
    Hom(𝟙, X) ⊗_ℤ Hom(𝟙, Y) ⟶ Hom(𝟙, X ⊗ Y)`, `g ⊗ h ↦ λ⁻¹ ≫ (g ⊗ h)`, is bijective;
  - `hc₁`: every endomorphism of the regular `R`-module is `(c₁ a).unop` for some `a`;
  - `hc₂`: `b ↦ (c₂ b).unop` is a bijection from `B` onto the endomorphisms of the regular
    `S`-module;
  - `hH`: with `regularIso χ : S ⊗_R R ≅ S`, the extension of scalars sends the action of `a`
    to the action of `f a`.

  Then for every `R`-module `M` the comparison for `H = Mod.extendScalars χ` and
  `e = regularIso χ` is an isomorphism at `M`.
- `isIso_comparison_app_of_iso θ e e' hH hH' hc₂ M h`: for additive functors `H ≅ H'` (by `θ`),
  identifications `e : H X₁ ≅ X₂`, `e' : H' X₁ ≅ X₂` compatible with the actions, and
  `b ↦ (c₂ b).unop` surjective, the comparison for `H'` is an isomorphism at `M` if the
  comparison for `H` is.
- `bijective_tensorSectionsMap F hF X Y`: if `F : C ⥤ Ab` is additive and monoidal with every
  `μ F X Y` an isomorphism, and for every `X` the map `evalSection F X : Hom(𝟙, X) ⟶ F X`,
  `g ↦ (ε F ≫ F g)(1)`, is bijective, then `tensorSectionsMap X Y` is bijective.

## Proofs

`isIso_comparison_app_of_iso`: the endomorphisms of `X₂` commute with each other, all being
scalars of the commutative ring `B` (`commute_of_surjective`). So
`u = e'⁻¹ ≫ θ⁻¹ ≫ e` (`transferUnit`) commutes with the scalars, and `x ↦ u ≫ x ≫ θ_M`
(`transferMap`) is a `B`-linear bijection `Hom(X₂, H M) ⟶ Hom(X₂, H' M)`. The comparison for `H'`
is the comparison for `H` followed by `transferMap` (`comparison_app_eq_comp`): the comparisons
are adjoint, for extension and restriction of scalars along `f`, to `m ↦ e⁻¹ ≫ H m` and
`m ↦ e'⁻¹ ≫ H' m`, and the second is the first followed by `transferMap`
(`coyonedaSectionsMap_app_comp_transferMap`, by naturality of `θ`).

`bijective_tensorSectionsMap`: by the lax monoidal unit law, `evalSection` turns
`tensorSectionsMap` into `μ F X Y` applied to `evalSection g ⊗ evalSection h`
(`evalSection_tensorSectionsMap_tmul`). As `μ F X Y` and both `evalSection`s are bijective, so is
`tensorSectionsMap X Y`.

`isIso_comparison_app`. Write `N = S ⊗_R M`, `π : S ⊗ M ⟶ N` (`extendProj`) for the coequalizer
of the two actions of `R`, and for a morphism `y` from a regular module write `η ≫ y` for its
value at the unit (`homSection`, `unitSection`).

1. Scalars as sections. By `hc₂`, each global section `s : 𝟙 ⟶ S` acts on `S` as a unique scalar
   `sectionScalar hc₂ s ∈ B`. This is additive and multiplicative, and inverse to
   `b ↦ η ≫ (c₂ b).unop` (`scalarSection`). By `hH`, a scalar `a ∈ A` acting on `R` as the
   section `r` is sent by `f` to the scalar of the section `r ≫ χ` (`map_eq_sectionScalar`).
2. A section `x : 𝟙 ⟶ M` lifts uniquely to `R ⟶ M` with value `x` at the unit
   (`liftSection`, from `Mod.regularLift`), so `Hom(R, M) = Hom(𝟙, M)`.
3. The comparison sends `b ⊗ m` to `λ⁻¹ ≫ (η ≫ (c₂ b) ⊗ η ≫ m) ≫ π`
   (`unitSection_comparison_tmul`).
4. The biadditive map `(s, x) ↦ sectionScalar s ⊗ liftSection x` (`descBilin`) defines
   `descTensor : Hom(𝟙, S) ⊗_ℤ Hom(𝟙, M) ⟶ B ⊗_A Hom(R, M)`, and through `hμ` a map
   `descHom : Hom(𝟙, S ⊗ M) ⟶ B ⊗_A Hom(R, M)`.
5. `descHom` coequalizes the two actions of `R` on `S ⊗ M` (`descHom_coequalizes`). On
   `s ⊗ r ⊗ x` (by `hμ`, applied twice, these generate `Hom(𝟙, (S ⊗ R) ⊗ M)` additively) one action gives
   `sectionScalar (s · (r ≫ χ)) ⊗ lift x`, the other `sectionScalar s ⊗ lift (r · x)`; by `hc₁`
   the action of `r` on `R` is a scalar `a`, so both are `sectionScalar s · f a ⊗ lift x`.
6. The unit being projective, `Hom(𝟙, -)` (`unitSections`) preserves the coequalizer `π`, so
   `descHom` factors as `descSections ∘ (π ∘ -)`.
7. Let `α` be the comparison at `M`. `descSections ∘ unitSection ∘ α` is the identity
   (checked on `b ⊗ m` with steps 1–4), so `α` is injective. For surjectivity, a morphism
   `y : S ⟶ N` has `η ≫ y = w ≫ π` for some `w : 𝟙 ⟶ S ⊗ M` (projectivity of the unit), and
   `w = tensorSectionsMap` of some tensor `t` (`hμ`); then `α (descTensor t)` and `y` have the same
   value at the unit, so they are equal (`unitSection_injective`).

## Provenance

This is derived content. The criterion is the categorical form of the following fact: if the
global sections functor is exact and monoidal (for example the sections over a final object
whose coverings all split), it commutes with the coequalizer and the tensor products defining an
extension of scalars `S ⊗_R M`, so the sections of `S ⊗_R M` are
`Γ(S) ⊗_{Γ(R)} Γ(M)`. Here projectivity of the unit replaces exactness and `hμ` replaces
monoidality of the sections, and `hc₁`, `hc₂` identify `Γ(R)`, `Γ(S)` with the rings of scalars
`A`, `B`.
