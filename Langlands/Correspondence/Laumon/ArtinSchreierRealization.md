# The arithmetic Artin–Schreier character sheaf in the Weil realization

## Mathematical content

Let `k` be a finite field with `q` elements and `ℓ` a prime different from the characteristic
of `k`. Let `AS : 𝔸¹_k ⟶ 𝔸¹_k`, `u ↦ u ^ q - u`, be the Artin–Schreier covering, and
`ψ : k → ℚ̄_ℓ^×` an additive character. The covering is Galois with group `k`, acting by the
translations `u ↦ u + a`. The character sheaf `ℒ_ψ` is the `ψ`-isotypic part of the pushforward of
the constant sheaf along `AS`: Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Exemple (1.1.3), with
`J = 𝔾_a`. weil-conjectures constructs it twice, and this module identifies the two
constructions.

- **The arithmetic sheaf.** `condensedArtinSchreierSheaf Λ k ψ` (module
  `WeilConjectures.AlgebraicGeometry.CondensedArtinSchreier`) works with condensed coefficients
  `Λ = ℚ̲̄_ℓ`. It is the image of the projector `P_ψ` on the pushforward `AS_* Λ` of the regular
  module. `P_ψ` is the sum over `a ∈ k` of the translation action `τ_a`, followed by
  multiplication by `q⁻¹ ψ(-a)`.
- **The Weil sheaf.** It is the image of the idempotent `e_ψ = q⁻¹ ∑_c ψ(-c) σ_c`
  (`WeilSheaf.artinSchreierIdempotent ψ`) on the Weil sheaf `AS_* ℚ̄_ℓ`
  (`WeilSheaf.artinSchreierPushforward k ℓ`).

Both are compared on the geometric fibre `𝔸¹_{k̄}`, as condensed Weil objects (condensed modules
with an isomorphism to their Frobenius pullback). Let `p : 𝔸¹_{k̄} ⟶ 𝔸¹_k` be the projection.
`geometricFiberWeilLowerStar` sends a condensed module `M` on `𝔸¹_k` to `p^* M` with its
Frobenius structure. `ProEtaleWeilSheaf.toCondensed` sends a Weil sheaf `F` to `E F`, where `E` is
the equivalence `adicSheafEquivCondensedMod` between `ℓ`-adic sheaves and condensed
`ℚ̲̄_ℓ`-modules.

**Theorem** (`condensedArtinSchreierSheaf_weil_comparison`). Let `k` be finite and
`ringChar k ≠ ℓ`, and let `ψ : AddChar k (PadicAlgCl ℓ)`. Regard `ψ` as a character with values
in the global sections of `ℚ̲̄_ℓ` through `Profinite.PadicAlgCl.constRingHom ℓ`. The following
condensed Weil objects on the geometric fibre of `𝔸¹_k` are isomorphic:

- `geometricFiberWeilLowerStar` of `condensedArtinSchreierSheaf (padicAlgClRingObj ℓ) k ψ`;
- `toCondensed` of the image of `WeilSheaf.artinSchreierIdempotent ψ` in Weil sheaves.

`condensedArtinSchreierSheafWeilIso k ℓ ψ` is an isomorphism between these two objects, chosen
from the theorem.

The arithmetic side uses the scheme `𝔸(PUnit; Spec k)` with its structure morphism, the form in
which `condensedArtinSchreierSheaf` is defined. The Weil side uses `affineLine k`, which is the
same scheme. The finite field enters through `[Finite k]`, and the sum defining `P_ψ` is taken
with the instance `Fintype.ofFinite k`.

## Proof

1. **The pushforwards.** The isomorphism `α : p^* AS_* Λ ≅ E (AS_* ℚ̄_ℓ)` of condensed Weil
   objects is a local notation `αAS`, built in three steps:
   - the base change isomorphism `lowerStarGeometricFiberWeilBaseChange` of `p^*` and `AS_*`
     (weil-conjectures);
   - `ĀS_*` of the descent description `toCondensedAdicConstantDescentIso` of the constant
     sheaf;
   - the comparison `lowerStarCompToCondensedIso` of the two pushforwards.

   Its underlying morphism is computed in `artinSchreierPushforwardWeilIso_hom_hom_f`:
   transport of the regular module, then the base change morphism
   `bc = lowerStarBaseChange`, then `ĀS_*` of the inverse unit comparison of `p^*`, then the
   inverse of `β : E (ĀS_* ℚ̄_ℓ) ≅ ĀS_* Λ`. The last two steps together are
   `artinSchreierPushforwardWeilIso_tail`. The underlying morphism of the descent description
   is `toCondensedAdicConstantDescentIso_hom_hom_f`.
2. **Translations.** `artinSchreier_translation_underlying` says that `bc ≫ ĀS_*(ε⁻¹) ≫ β⁻¹`
   intertwines `p^*(τ_c)` with `E(σ_c)`. It combines two results:
   - `condensedArtinSchreierTranslationAction_baseChange_named` (module
     `Langlands.Correspondence.Laumon.ArtinSchreierDeck`): base change turns `p^*(τ_c)` into the
     regular deck endomorphism of the geometric translation;
   - `map_artinSchreierTranslationSheafHom_comp_artinSchreierPushforwardCondensedIso_hom`: `β`
     turns `E(σ_c)` into the same deck endomorphism. This is checked on sections, through the
     section formulas of the two actions.
3. **Scalars.** The categories of condensed modules carry their linear structures over the global
   sections of `ℚ̲̄_ℓ` (`Mod.linearOfRingHom`). `CondensedRing.linear_lowerStar_globalSections`
   says that pushforward is linear. `adicSheafEquivCondensedMod_map_smul_lowerStar_unit` says
   that `E` sends multiplication by `b ∈ ℚ̄_ℓ` on `f_* ℚ̄_ℓ` to the action of the constant
   section `b`. Its proof transports, along the comparison of `E` with pushforwards, the
   corresponding statement for the unit (`adicSheafEquivCondensedModUnitIso_inv_comp_map_smul_comp_hom`
   in weil-conjectures).
4. **Projectors.** Both projectors become weighted sums of the translations, with the same
   weights `q⁻¹ ψ(-a)`:
   - `upperStar_map_condensedArtinSchreierProjector`, from `condensedArtinSchreierProjector_eq_sum`
     of weil-conjectures and the linearity of `p^*`;
   - `toCondensed_map_artinSchreierIdempotent_hom_f`, from step 3.

   `artinSchreierPushforwardWeilIso_projector_hom_f` then gives the intertwining on underlying
   sheaves, termwise. `artinSchreierPushforwardWeilIso_projector` states it for condensed Weil
   objects.
5. **Images.** `geometricFiberWeilLowerStar` is exact, so it preserves images
   (`PreservesImage.iso`). Conjugation by `α` identifies the images of the two projectors. The
   inclusion of Weil sheaves into pro-étale Weil sheaves preserves kernels and cokernels, and
   `toCondensed` is an equivalence, so their composite preserves abelian images
   (`Abelian.PreservesImage.iso`).

The remaining declarations are general lemmas used along the way:

- lemmas on the underlying morphisms of `geometricFiberWeilLowerStar`,
  `geometricFiberMapWeilLowerStar`, and the forgetful functor from algebras with invertible
  structure morphism;
- transport lemmas for `eqToHom` and `HEq`;
- `comp_eq_comp_of_sum_eq`: weighted sums of endomorphisms that are intertwined term by term are
  intertwined.

## Implementation notes

The isomorphisms `β`, the descent piece `δ` and `α` are local notations (`βAS`, `δAS`, `α₀AS`,
`αAS`), not definitions. Lean abstracts the proofs in a definition's value into auxiliary
constants, and statements about the unfolded definition then differ from the original terms in
those constants. Comparing such terms under the base change transformation is too costly for the
kernel.

The regular modules and the unit comparison that occur as arguments of the base change
transformation are the named constants `artinSchreierRegular`, `geometricArtinSchreierRegular`
and `artinSchreierUnitIso` of `Langlands.Correspondence.Laumon.ArtinSchreierDeck`. They are used
verbatim, so that the instance terms agree with those of the base change statements.

The module turns off two instances:

- `ModuleRingedComparison.internalPullMonoidal`, a second monoidal structure on the pullback of
  module objects; the weil-conjectures results used here are stated with
  `CondensedRing.monoidal_upperStar`;
- `CategoryTheory.sfbRegularAbMonoidal`.
