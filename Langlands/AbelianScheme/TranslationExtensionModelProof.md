# Proof of `TranslationExtensionModelStatement`

Module `Langlands.AbelianScheme.TranslationExtensionModelProof`. The theorem
`Langlands.AbelianScheme.translationExtensionModel` proves the Library statement
`Langlands.AbelianScheme.TranslationExtensionModelStatement`:

Let `R` be a discrete valuation ring with fraction field `K`, `B` an abelian variety over `K`,
and `W` a smooth, separated, quasi-compact `R`-scheme, locally of finite type, whose generic
fibre is isomorphic to `B` over `K` and which has the weak Néron mapping property
(`Langlands.AbelianScheme.WeakNeronMappingProperty`). Then there are an `R`-scheme `X`, smooth,
separated, locally of finite type, quasi-compact and surjective onto `Spec R`, and an
isomorphism `e : B ≅ X_K` over `K`, with the translation extension property
(`Langlands.AbelianScheme.TranslationExtensionProperty`): for every smooth `R`-scheme `Z` and
every `K`-morphism `a : Z_K ⟶ B`, the morphism `(z, x) ↦ e (a(z) · e⁻¹(x))` of generic fibres
extends to an `R`-morphism `t : V ⟶ X` on an open subscheme `V` of `Z ×_R X` which contains the
generic fibre and meets every irreducible component of the closed fibre, and
`(z, x) ↦ (z, t(z, x))` is a flat morphism `V ⟶ Z ×_R X`.

## Proof

The theorem is the application of two Library results:

- `Langlands.AbelianScheme.omegaMinimalOpen` (module
  `Langlands.AbelianScheme.OmegaMinimalOpenProof`) proves
  `Langlands.AbelianScheme.OmegaMinimalOpenStatement`: for every isomorphism `e₀ : B ≅ W_K` the
  weak Néron model `W` has an open subscheme `U` which contains the generic fibre, meets the
  closed fibre, and such that for every smooth `R`-scheme `Z`, every `a : Z_K ⟶ B`, every open
  `V` of `Z ×_R U` and every `R`-morphism `v : V ⟶ W` given on the generic fibre by
  `(z, x) ↦ e₀ (a(z) · e₀⁻¹(x))`, the morphism `v` takes values in `U` and
  `(z, x) ↦ (z, v(z, x))` is a flat morphism `V ⟶ Z ×_R W`.
- `Langlands.AbelianScheme.OmegaMinimalOpen.translationExtensionModelStatement_of_omegaMinimalOpenStatement`
  (module `Langlands.AbelianScheme.TranslationExtensionModelOfOmegaMinimalOpen`) proves the
  implication `OmegaMinimalOpenStatement → TranslationExtensionModelStatement`.

The second result takes `X := U`, as an `R`-scheme through `U ⟶ W ⟶ Spec R`, and
`e := e₀` followed by the inverse of the isomorphism `U_K ⟶ W_K`. Its steps, written out on
the page of that module, are:

1. `U ⟶ Spec R` is smooth, separated and locally of finite type because `U ⟶ W` is an open
   immersion, and quasi-compact because `W` is locally noetherian.
2. `U ⟶ Spec R` is surjective: `U` meets the closed fibre, and the image of the unit section of
   `B` lies in the generic fibre of `W`, which is contained in `U`.
3. For smooth `Z` and `a : Z_K ⟶ B`, the scheme `Z ×_R U` is smooth over `R`, so the weak Néron
   mapping property of `W` extends `(z, x) ↦ e₀ (a(z) · e₀⁻¹(x))` to an `R`-morphism
   `v : V ⟶ W` on an open `V` of `Z ×_R U` containing the generic fibre and meeting every
   irreducible component of the closed fibre. By the property of `U`, `v` factors through a
   morphism `t : V ⟶ U`, and `(pr₁, v) : V ⟶ Z ×_R W` is flat; since `Z ×_R U ⟶ Z ×_R W` is an
   open immersion, `(pr₁, t) : V ⟶ Z ×_R U` is flat. The formula for `t` on the generic fibre
   follows from the formula for `v`.

## Provenance

The statement is the relative form of Bosch, Lütkebohmert and Raynaud, *Néron Models*
(Springer, 1990), §4.3, Proposition 4 (printed pp. 106–107; literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`), which rests on Lemma 1, Proposition 2 and
Lemma 3 of that section (printed pp. 104–106). BLR glue representatives of the `ω`-minimal
components of a weak Néron model along their generic fibres and shrink them to get a separated
scheme. The proof here uses a different model, an open subscheme of the given weak Néron model
`W`, which is separated because `W` is: the open `U` of `omegaMinimalOpen`, built there from
the minimal order of an invariant frame of differential forms along the closed fibre (the
order of BLR §4.3 before Lemma 1 and the minimum in the proof of Proposition 2 (i)). The
flatness of the extended translations is obtained there from the order comparison of Lemma 1
and the Jacobian criterion (BLR §2.2, Corollary 10), in place of the open-immersion statement
of Proposition 4 (iii); the extensions themselves come from the weak Néron mapping property of
`W`.
