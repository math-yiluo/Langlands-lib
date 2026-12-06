# Field monodromy acting by a scalar on global sections

Module `Langlands.Correspondence.Laumon.FieldMonodromySectionScalar`, namespace
`Langlands.Henniart.Laumon`.

Let `K` be a field, `Ω` a separable closure, `G` a lisse `ℓ`-adic sheaf on `Spec K` and
`σ ∈ Gal(Ω/K)`. `fieldMonodromy ℓ K Ω G σ` (module `Langlands.Correspondence.Laumon.FieldMonodromy`)
is the action of `σ` on the stalk of `G` at the geometric point
`fieldGeometricPoint K Ω : Spec Ω̄ ⟶ Spec K`, `Ω̄ = AlgebraicClosure Ω`, and
`fieldGaloisSpecIso σ` is the automorphism `Spec σ̄` of `Spec Ω̄` over `Spec K` given by the lift
`σ̄` of `σ`. Let `M` be the condensed model of `G`, the `ℚ̄_ℓ`-module object
`(adicSheafEquivCondensedMod ℓ (Spec K)).functor.obj G.obj`.

## Main statement

`upperStarSectionMap_fieldGaloisSpecIso_eq`: if `fieldMonodromy ℓ K Ω G σ v = c • v` for all `v`,
then for every global section `w : 𝟙 ⟶ x^* M` of the pullback along
`x = fieldGeometricPoint K Ω`,

`upperStarSectionMap (ℚ̄_ℓ) (fieldGaloisSpecIso σ).hom _ M w = scalarEndRingHom ℓ (Spec Ω̄) c ≫ w`.

That is, pulling a section back along `Spec σ̄` multiplies it by `c`. This is Laumon (1987),
(2.1.2) (a sheaf on `Spec K` is the Galois module of its fibre at a geometric point), read on
global sections of condensed module objects.

## Proof

The lemma `fieldMonodromy_eq_galoisGlobalSections` (module
`Langlands.Correspondence.Laumon.FieldMonodromyArtinSchreier`) identifies `fieldMonodromy` with
the Galois action `galoisGlobalSections` (weil-conjectures) on the global sections of `x^* G`.
The lemmas of the file then pass from `ℓ`-adic sections to condensed sections; the lemmas they
cite are those of weil-conjectures:

- `exists_condensedSectionOfAdicSection_eq`: every global section of the pullback of the
  condensed model is `condensedSectionOfAdicSection x H β` for an `ℓ`-adic section
  `β : 𝟙 ⟶ x^* H`; take for `β` the preimage under the fully faithful functor
  `adicSheafEquivCondensedMod` of `w`, conjugated by the unit isomorphism
  `adicSheafEquivCondensedModTensorUnitIso` and the pullback comparison
  `adicUpperStarCompCondensedModIso`.
- `adicUpperStarSectionMap_eq_smul_comp`: if `galoisGlobalSections σ x h H` is the
  multiplication by `c`, then `adicUpperStarSectionMap σ x h H β = c • 𝟙 ≫ β`. Both sides are
  determined by their global sections (`bijective_globalSectionOfModHom`); the section of the
  left side is the Galois image of the section of `β`
  (`galoisGlobalSections_globalSectionOfModHom`), and that of the right side is `c` times it
  (`adicGlobalSectionOfHom_comp_smul`).
- `upperStarSectionMap_eq_comp_of_smul`: the same for a condensed section `w`, with `c • 𝟙`
  replaced by its condensed image `s`, by `condensedSectionOfAdicSection_adicUpperStarSectionMap`
  (weil-conjectures: the condensed section of a pulled-back `ℓ`-adic section is the pulled-back
  condensed section).
- `adicSmul_algebraicClosure_eq_scalarEndRingHom`: on `Spec Ω̄` the condensed image of `c • 𝟙` is
  `scalarEndRingHom ℓ (Spec Ω̄) c`. It is the weil-conjectures lemma
  `adicSheafEquivCondensedModTensorUnitIso_inv_comp_map_smul_comp_hom`, stated for the ring
  structure of `AlgebraicClosure Ω` that appears in the type of `fieldGeometricPoint`.

The main statement is `upperStarSectionMap_eq_comp_of_smul` with `σ = Spec σ̄`, `x` the geometric
point and `s = scalarEndRingHom ℓ (Spec Ω̄) c`.
