# Points over the generic fibre and uniqueness of extensions

The module `Langlands.AbelianScheme.TranslationExtension.Basic` collects elementary facts
used in the construction of the birational group law of a model with the translation
extension property (`Langlands.AbelianScheme.TranslationExtensionModelStatement`). Here
`R` is a commutative ring, `K` an `R`-algebra and `Spec K ⟶ Spec R` the morphism
`NeronModelInfra.specGenericFibreInclusion R K`.

## Points over `Spec K`

- `kpt Y k q hq`: for a scheme `Y` over `Spec R`, a morphism `k : S ⟶ Spec K` and a
  morphism `q : S ⟶ Y` whose composite to `Spec R` is `k ≫ (Spec K ⟶ Spec R)`, the
  induced morphism `Over.mk k ⟶ Y_K` over `Spec K` into the generic fibre
  `Y_K = (Over.pullback (Spec K ⟶ Spec R)).obj Y`, given by `pullback.lift q k hq`.
- `kpt_left`, `kpt_left_fst`, `kpt_congr`, `kpt_comp` compute it; `eq_kpt` writes every
  morphism `Over.mk k ⟶ Y_K` in this form.

## Uniqueness of extensions

`ext_of_generic`: if `R` is a domain with fraction field `K`, `t : T ⟶ Spec R` is flat and
`f : A ⟶ Spec R` is separated, two morphisms `φ, ψ : T ⟶ A` over `Spec R` agree as soon
as `p ≫ φ = p ≫ ψ` for every `p : S ⟶ T` whose composite to `Spec R` factors through
`Spec K`. The proof applies the Library theorem
`NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated` to the
restrictions of `φ` and `ψ` to the generic fibre, taking for `p` the projection
`T ×_R Spec K ⟶ T`.

## The generic point of a discrete valuation ring

For a discrete valuation ring `R` with fraction field `K`, `isLocalizationAway_fractionRing_of_dvr`
identifies `K` with the localization at a uniformizer. The instance
`SmoothDvrUnitOrder.isOpenImmersion_specGenericFibreInclusion` makes `Spec K ⟶ Spec R` an open
immersion. Its image is the complement of the closed point by
`OmegaMinimalOpen.specGenericFibreInclusion_base_ne_closedPoint` and
`WeakNeronLifting.mem_range_of_ne_closedPoint`.
