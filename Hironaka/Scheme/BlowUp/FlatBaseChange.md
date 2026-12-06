# Blow-ups commute with flat base change

Module `Hironaka.Scheme.BlowUp.FlatBaseChange`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`HironakaIsInvertible.comap_of_flat` preserves local generation by a nonzerodivisor under flat pullback, because flatness preserves injectivity of multiplication. `IsBlowUp.exists_isPullback_of_flat` uses this for flat `g : X₁ ⟶ X₂`: if `π₂` is a blowup of `X₂` along `I` and `π₁` a blowup of `X₁` along `I.comap g` (both in the sense of `IsBlowUp`), there is `φ : B₁ ⟶ B₂` making `B₁ = X₁ ×_{X₂} B₂`. The maps `B₁ → X₁ ×_{X₂} B₂` and back are universal lifts, and uniqueness of lifts makes them inverse; no Noetherian or finiteness hypothesis is used.

`exists_isPullback_of_etale` uses flatness of étale morphisms. `exists_isPullback_prod` applies the theorem to the projection from `Z ×_S Y` when `Z → S` is flat. Pasting the two pullback squares identifies the blowup of `Z ×_S Y` along the pullback of `a` on `Y` with `Z ×_S Bl_a Y`. `exists_restrictIso_of_isPullback` reads a pullback square over an open `U ⊆ X` as an isomorphism `B′ ≅ π⁻¹(U)` carrying `π′` to the restriction `π ∣_ U`. These results concern flat changes of base, not arbitrary base maps.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.comap_of_flat` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.comap_of_flat` here.
- The header comment of the file says where it was copied from and what was changed.
