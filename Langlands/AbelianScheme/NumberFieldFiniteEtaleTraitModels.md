# Localizing number-field model families at a finite place

Let `K` be a number field and `S` a finite set of finite places of `K`. For a
finite place `v ∉ S`, the ring of `S`-integers lies in the localization
`O_(v)` of the integers of `K` at `v`. `placeLocalizationMap S v hv` is the
corresponding morphism `Spec O_(v) ⟶ Spec O_{K,S}`, and `placeGenericMap v` is
the generic point `Spec K ⟶ Spec O_(v)`. Their composite is the generic point of
`Spec O_{K,S}` (`placeGenericMap_comp_localizationMap`).

For a `NumberFieldAbelianModel` `M` of a scheme `X` over `K` with an abelian
scheme `A` over it, `genericMap` is the inclusion of `X` as the generic fibre of
the model `M.model`, and `genericMap_isPullback` records that this square over
`Spec K ⟶ Spec O_{K,S}` is a pullback.

At `v ∉ S`, `placeModel` is the base change of the model along
`placeLocalizationMap`. Its structure morphism `placeStructure` to `Spec O_(v)`
is smooth and proper, being a base change of the smooth proper model.
`placeGeneric` is the induced morphism from `X`, and `placeGeneric_isPullback`
shows that `X` is the generic fibre of the localized model: the square formed
with `X ⟶ Spec K` and `placeGenericMap v` is a pullback. This follows by pasting
with the pullback square defining the localized model. `placeExtension` is the
base change of the model's abelian scheme to the localized model, and
`placeAbelianGenericIso` identifies its restriction to `X` with `A`.

For a second model `M'` over the same `S`-integers and a morphism
`gS : M.model ⟶ M'.model` over `Spec O_{K,S}`, `placeArrow` is the induced
morphism of localized models over `Spec O_(v)`. `placeArrow_isPullback` shows
that it is a base change of `gS`, so it is étale or finite whenever `gS` is
(`placeArrow_etale`, `placeArrow_isFinite`). If `gS` restricts on generic fibres
to a morphism `g : X ⟶ X'`, in the sense that the generic-fibre square with the
two generic identifications commutes, then `placeGeneric_placeArrow` gives the
corresponding square `placeGeneric ≫ placeArrow = g ≫ placeGeneric`.

`exists_placeModelFamily_with_etaleArrows` combines this with
`exists_numberFieldAbelianModelFamily_with_etaleArrows`. Let finitely many
schemes `X i`, smooth and proper over `K`, carry abelian schemes `A i`, and let
finitely many arrows `g a : X (source a) ⟶ X (target a)` over `K` be étale.
Then there is a finite set `S` of finite places such that at every finite place
`v ∉ S` there are schemes `𝒳 i`, smooth and proper over `O_(v)`, with
morphisms `X i ⟶ 𝒳 i` exhibiting `X i` as their generic fibres, abelian schemes
on `𝒳 i` restricting to `A i`, and finite étale morphisms
`𝒳 (source a) ⟶ 𝒳 (target a)` over `O_(v)` that restrict to `g a` on the
generic fibres. The models and arrows are the localizations at `v` of one
common family over the `S`-integers.
