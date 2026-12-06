# The strict transform is a blow-up

Module `Hironaka.Scheme.BlowUp.Transform.StrictTransform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

## Main result

`exists_iso_strictTransform_subscheme`: let `π : B ⟶ X` be a blow-up of `X` along `D` and `π' : B' ⟶ V(J)` a blow-up of the closed subscheme `V(J)` along `D.comap ι`, both in the sense of `IsBlowUp` (admissible, and every admissible morphism lifts uniquely), with `ι = J.subschemeι`. Then `B'` is isomorphic to the closed subscheme of `B` cut out by the strict transform `Jˢ = J.strictTransformAlong π (D.comap π)`, compatibly with the maps to `X`.

The proof uses only the universal property, no charts. The lift `φ : B' ⟶ B` of `π' ≫ ι` kills `Jˢ`, since `J.comap π` pulls back to `⊥` and an invertible ideal sheaf has no torsion; so `φ` factors through `V(Jˢ)`. Conversely `V(Jˢ) ⟶ B ⟶ X` factors through `V(J)` and is admissible for `D.comap ι`, so it lifts to `B'`. The two maps are inverse by uniqueness of lifts.

## Lemmas on ideal sheaves

- `hironaka_comap_mul`, `hironaka_comap_pow`, `comap_iSup`: the inverse image commutes with products, powers and suprema; `exists_affineOpens_le_preimage` gives the affine cover used.
- `comap_colon_le`, `comap_saturate_le`: colons and saturations pull back into the colons and saturations of the pulled-back ideals (inclusions only).
- `colon_pow_bot_of_isInvertible`, `saturate_bot_of_isInvertible`: for `E` invertible, `(⊥ : Eⁱ) = ⊥` and the saturation of `⊥` is `⊥`.
- `colon_saturate_of_fg`: if every `K(U)` is finitely generated, `(I.saturate K : K) = I.saturate K`. Finitely many generators each land in some `(I : K^{iₖ})`; take the largest index plus one.
- `comap_subschemeι_eq_bot`: `I.comap I.subschemeι = ⊥`.
- `isInvertible_comap_subschemeι_of_colon_eq`: for `E` invertible and `(S : E) = S`, the restriction of `E` to `V(S)` is invertible, since a local generator `e` stays a nonzerodivisor modulo `S(U)`.

These are stated in `AlgebraicGeometry.Scheme.IdealSheafData`.

## References

[Sta, Tag 080E]; [Hau14, Corollary 5.2 (a)]; [Hau14, Definition 4.4]; [Sta, Tag 080A].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Transform/StrictTransform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.comap_mul` is `AlgebraicGeometry.Scheme.IdealSheafData.hironaka_comap_mul` here; `AlgebraicGeometry.Scheme.IdealSheafData.comap_pow` is `AlgebraicGeometry.Scheme.IdealSheafData.hironaka_comap_pow` here.
- The header comment of the file says where it was copied from and what was changed.
