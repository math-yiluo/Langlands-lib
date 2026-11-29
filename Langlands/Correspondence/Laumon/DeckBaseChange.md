# Deck endomorphisms and base change of condensed pushforwards

This module belongs to the comparison of the arithmetic Artin–Schreier sheaves with their Weil
counterparts in `Langlands.Correspondence.Laumon.FourierRealization`. It is a statement about
pullback and pushforward of module objects, with no Artin–Schreier input.

## Setting

`Λ` is a commutative monoid object in condensed abelian groups, and `Λ_X` is its pullback to a
scheme `X`. `f_*` and `f^*` are the pushforward and pullback of module objects over these rings on
the pro-étale sites (`CondensedRing.lowerStar`, `CondensedRing.upperStar`). For `f : X ⟶ Y` and
an endomorphism `σ` of `X` with `σ ≫ f = f`, weil-conjectures defines the regular deck
endomorphism `CondensedRing.regularDeckEnd Λ f σ hσ` of `f_* Λ_X`. On sections it pulls back
along `σ`.

## Abstract part

- `CategoryTheory.Adjunction.map_homEquiv_conjugate_comp_counit`. This is the adjoint, under
  `F ⊣ G`, of a morphism `G(η^♭) ≫ c`, where `η^♭` is the adjoint of `η` under `H ⊣ I` and `c`
  is the conjugate of an isomorphism `θ : F ≅ F ⋙ H`.
- `CategoryTheory.Adjunction.map_exchangeRight_app_comp_counit`. This is the adjoint of an
  exchange morphism (`exchangeRight`).
- `CategoryTheory.Adjunction.deck_baseChange` is the abstract statement. Take a square of
  adjunctions with a comparison of the left adjoints, deck data on both rows, and an
  endomorphism `d` whose adjoint has the prescribed form. Then the exchange (base change)
  morphism intertwines the image of `d` with the deck endomorphism on the other row.

## Module objects

- `CondensedRing.upperStar_map_regularDeckEnd_comp_counit` computes the adjoint
  `f^*(deck_σ) ≫ ε_f` of a regular deck endomorphism. It is the restriction of the pushforward to
  the sheet `σ` (`CondensedRing.stalkLowerStarProj`), followed by the unit comparison of `σ^*`.
- `CondensedRing.upperStarCongr_hom_app_regular_comp_εIso_inv` and
  `CondensedRing.upperStarComp_hom_app_regular_unit` are the coherences of the unit comparisons
  with the comparisons `upperStarCongr` and `upperStarComp`.
- `CondensedRing.upperStar_deck_square_coherence` (and its expanded form
  `upperStar_deck_square_coherence_flat`) is the pseudofunctoriality coherence between the deck
  comparisons and the square comparisons `upperStarSquareComparison`.
- `CondensedRing.deckEnd_lowerStarBaseChange` is the main statement. Take a commutative square
  `g' ≫ f = f' ≫ g` (`sq : CommSq g' f' f g`), endomorphisms `σ` of `X` over `Y` and `σ'` of
  `X'` over `Y'` with `σ' ≫ g' = g' ≫ σ`, and an endomorphism `d` of `f_* Λ_X` whose adjoint is
  `stalkLowerStarProj ≫ ε_σ⁻¹`. Then
  `g^*(d) ≫ bc ≫ f'_*(ε_{g'}⁻¹) = bc ≫ f'_*(ε_{g'}⁻¹) ≫ deck_{σ'}`. Here
  `bc = (lowerStarBaseChange Λ sq).app Λ_X` is the base change morphism
  `g^* f_* Λ_X ⟶ f'_* g'^* Λ_X`, and `ε_{g'}` is the unit comparison `Λ_{X'} ≅ g'^* Λ_X`.
- `CondensedRing.regularDeckEnd_lowerStarBaseChange` is the case `d = deck_σ`.

## Proof

The main statement is the abstract one applied to the adjunctions `f^* ⊣ f_*` and
`f'^* ⊣ f'_*`, the square comparison of `sq`, and the deck comparisons
`(σ ≫ f)^* ≅ σ^* f^*` and `(σ' ≫ f')^* ≅ σ'^* f'^*`. The hypotheses of the abstract statement are
the pseudofunctoriality coherence above, the unit coherences, the counit description of `d`, that
of the regular deck endomorphism of `σ'`, and the adjoint of the exchange morphism. The module
imports only `CondensedDeckEvaluation` and `UpperLowerStar.BaseChange` of weil-conjectures.
