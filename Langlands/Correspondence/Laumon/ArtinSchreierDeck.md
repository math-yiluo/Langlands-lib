# The translations of the Artin–Schreier covering and base change to `k̄`

## Mathematical content

Let `k` be a finite field with `q` elements. The Artin–Schreier map
`AS_q : 𝔸¹_k ⟶ 𝔸¹_k`, `x ↦ x ^ q - x`, is the Lang isogeny of the additive group. It is a Galois
covering with group `k`, acting by the translations `σ_c : x ↦ x + c` (Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
Exemple (1.1.3), pp. 138–139, with `J = 𝔾_a`). Pushing the covering out along a character gives
the Artin–Schreier sheaf. With condensed coefficients `Λ`, weil-conjectures defines this sheaf as
an image of a projector on `AS_* Λ`, built from the translation action
`condensedArtinSchreierTranslationAction Λ k c` (module
`WeilConjectures.AlgebraicGeometry.CondensedArtinSchreier`).

This module compares that action with its base change to `k̄`. Let `p : 𝔸¹_{k̄} ⟶ 𝔸¹_k` be the
projection from the geometric fibre. Let `ĀS` and `σ̄_c` be the base changes of `AS_q` and `σ_c`
(`geometricArtinSchreierMapOfCard k`, `geometricArtinSchreierTranslation k c`).

## Declarations

- `artinSchreierMap_isOver` (instance): `AS_q` is a morphism over `Spec k`.
- `artinSchreierTranslation_over`, `geometricArtinSchreierTranslation_comp`
  (`σ̄_c ≫ ĀS = ĀS`), and `geometricArtinSchreierTranslation_comp_geometricFiberProj`
  (`σ̄_c ≫ p = p ≫ σ_c`).
- `upperStar_map_condensedArtinSchreierTranslationAction_comp_counit` computes the adjoint of the
  translation action: `AS^*(τ_c) ≫ ε_{AS}` is the restriction to the sheet `σ_c` followed by the
  unit comparison of `σ_c^*`. The proof uses the chart lemmas
  `condensedArtinSchreierChart_translation` and `condensedArtinSchreierChart_zero` of
  weil-conjectures.
- `condensedArtinSchreierTranslationAction_baseChange` is the main statement. The base change
  morphism `bc : p^* AS_* Λ ⟶ ĀS_* p^* Λ`, followed by `ĀS_*` of the inverse unit comparison of
  `p^*`, intertwines `p^*(τ_c)` with the regular deck endomorphism of `ĀS_* Λ` defined by
  `σ̄_c`: `p^*(τ_c) ≫ bc ≫ ĀS_*(ε_p⁻¹) = bc ≫ ĀS_*(ε_p⁻¹) ≫ deck_{σ̄_c}`. It is
  `CondensedRing.deckEnd_lowerStarBaseChange` (module
  `Langlands.Correspondence.Laumon.DeckBaseChange`) for the base change square of `AS_q` along
  `p`, with the previous statement as the counit hypothesis.
- `condensedArtinSchreierTranslationAction_baseChange_of_eq` is the same statement with the
  regular modules, the unit comparison, the translation and the deck endomorphism replaced by
  variables constrained by equations (`HEq` for the morphisms). It applies to any presentation
  of these terms.
- `artinSchreierRegular Λ k` and `geometricArtinSchreierRegular Λ k` are the regular module
  objects of `Λ` on `𝔸¹_k` and on `𝔸¹_{k̄}`, and `artinSchreierUnitIso Λ k` is the unit
  comparison `Λ_{𝔸¹_{k̄}} ≅ p^* Λ_{𝔸¹_k}`. `condensedArtinSchreierTranslationAction_baseChange_named`
  is the main statement written with these named objects.
- `condensedArtinSchreierPushforward_eq`: the pushforward `AS_* Λ`
  (`condensedArtinSchreierPushforward`) is `AS_*` of `artinSchreierRegular Λ k`.

## Use of the named objects

A module that imports further parts of weil-conjectures can find other instances for the
coefficient module objects, so the regular module elaborates there to a different term. The
named objects fix one term. A statement that uses them can be instantiated from this module
without comparing two elaborations of the regular module inside the base change
transformation. The module imports only `DeckBaseChange`, `CondensedArtinSchreierChartAction` and
`GeometricFrobenius`.
