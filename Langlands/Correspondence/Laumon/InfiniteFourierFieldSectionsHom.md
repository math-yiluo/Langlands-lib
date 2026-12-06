# Sections over the geometric generic point and the generic monodromy

Module `Langlands.Correspondence.Laumon.InfiniteFourierFieldSectionsHom`. It contains
auxiliary constructions and lemmas only; it states no result of the literature. It
connects the identification `fieldSectionsMonodromyHom` of the module
`FieldSectionsMonodromyHom` with complexes on an arbitrary scheme `X` restricted to a
point `Spec K ⟶ X`, and specializes it to the Fourier transform at `∞'`.

## Setting

`ℓ` is a prime and `Λℓ = Profinite.padicAlgClRingObj ℓ` is the condensed ring of `ℚ̄_ℓ`.
`K` is a field with separable closure `Ω`, `q = specFieldMap K Ω : Spec Ω ⟶ Spec K`,
`b : Spec K ⟶ X` a morphism of schemes and `γ : Spec Ω ⟶ X` with `h : q ≫ b = γ`. `M` is
a complex on `X` with `ℚ̄_ℓ`-coefficients, `G` a lisse sheaf on `Spec K` and
`φ : Hⁿ(Lb^* M) ≅ G` (through `adicSheafEquivCondensedMod`). For a scheme `Y`,
`schemeSectionsUnit Λ Y n = Lπ_Y^*(Λ[-n])` (module `SchemeSectionsHom`).

## Contents

- `schemeSectionsTransport_comp_compOfEq_hom`: transport along `φ : Y' ⟶ Y` commutes with
  composing with the composition isomorphism `L(a ≫ b)^* C₀ ≅ La^* Lb^* C₀`. It is the
  statement `schemeSectionsTransport_comp_compOfEq` of the module
  `SchemeSectionsTransport` composed with the inverse isomorphism.
- `homologyUpperStarAdicIso b n M H ψ`: for an `ℓ`-adic sheaf `H` with `ψ : Hⁿ(M) ≅ H`,
  the isomorphism `Hⁿ(Lb^* M) ≅ b^* H`. It is built from `leftDerivedUpperStarHomologyIso`
  (`Hⁿ` commutes with the derived pullback), the pullback of `ψ`, and
  `adicUpperStarCompCondensedModIso` (the pullback commutes with the equivalence between
  `ℓ`-adic sheaves and module objects).
- `fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ`: sends
  `u : Lπ^*(Λ[-n]) ⟶ Lγ^* M` on `Spec Ω` to
  `fieldSectionsMonodromyHom (u ≫ (Lγ^* M ≅ Lq^* Lb^* M))`, an element of the stalk of
  `G` at the geometric point `fieldGeometricPoint K Ω`.
  - `bijective_fieldBaseChangeMonodromyHom`: it is bijective, since
    `fieldSectionsMonodromyHom` is (`bijective_fieldSectionsMonodromyHom`) and composing
    with an isomorphism is.
  - `fieldBaseChangeMonodromyHom_fieldMonodromy`: for `σ ∈ Gal(Ω/K)` with
    `Spec σ ≫ γ = γ`, it carries the transport along `Spec σ` (the canonical action of
    `Spec σ` over `X`) to the monodromy action `fieldMonodromy ℓ K Ω G σ`. The proof moves
    the composition isomorphism past the transport
    (`schemeSectionsTransport_comp_compOfEq_hom`) and applies
    `fieldSectionsMonodromyHom_fieldMonodromy`.
  - `fieldBaseChangeMonodromyHom_add`, `fieldBaseChangeMonodromyHom_smul`: it is additive,
    and it carries the precomposition with `pointUnitScalar n (constRingHom ℓ c)` (the
    multiplication by `c ∈ ℚ̄_ℓ` on `Lπ^*(Λ[-n])`) to the multiplication by `c`. Both
    follow from the statements `fieldSectionsMonodromyHom_add` and
    `fieldSectionsMonodromyHom_smul` of the module `FieldSectionsMonodromyLinear`.

## The Fourier transform at `∞'`

`k` is a finite field of characteristic different from `ℓ`, `ψ : k → ℚ̄_ℓ` an additive
character and `K` a bounded constructible complex on the affine line `A`. `M∞` is the
Fourier transform `FTψ(K) = (boundedConstructibleArithmeticFourier k ℓ ψ).obj K` on the
dual line `A'`.

- `specFieldMap_comp_puncturedEndToLine_infinity k`: the geometric generic point
  `infiniteFourierGenericToLine k` of `A'` at `∞'` is the composite of
  `Spec Ω_s ⟶ Spec (endField k)` with the punctured trait
  `puncturedEndToLine k .infinity` (true by definition).
- `infiniteFourierEndHomologyIso ℓ ψ K n`: `Hⁿ` of the restriction of `FTψ(K)` to the
  punctured trait at `∞'` is the module object of the lisse sheaf
  `infinityEndLisseSheaf k ℓ (FTψ K) n` (the pullback of `𝓗ⁿ(FTψ K)`), by
  `homologyUpperStarAdicIso` and the counit of `adicSheafEquivCondensedMod`.
- `infiniteFourierMonodromyHom ℓ ψ K n`: `fieldBaseChangeMonodromyHom` for these data. It
  identifies morphisms `Lπ^*(Λ[-n]) ⟶ Lγ^* FTψ(K)` on `Spec Ω_s` with the generic
  monodromy at `∞'` (the stalk of `infinityEndLisseSheaf` at the geometric point).
  `bijective_infiniteFourierMonodromyHom`, `infiniteFourierMonodromyHom_fieldMonodromy`,
  `infiniteFourierMonodromyHom_add` and `infiniteFourierMonodromyHom_smul` are the four
  properties above in this case.
