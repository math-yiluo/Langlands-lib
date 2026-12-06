# A composite of two blow-ups is a single blow-up: the descended centre

Module `Hironaka.Scheme.BlowUp.Composite`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For ideal sheaves `J` and `L` with `L` invertible, `blowUp.exists_mul_isInvertible_iso` gives an isomorphism `Bl_{JL} ≅ Bl_J` over the base, and it is the only morphism over the base. The blow-up of `JL` is the blow-up of `Bl_J` along the pullback of `L` (`blowUp.exists_mulIso`); that pullback is invertible, so the second blow-up map is an isomorphism. Uniqueness is the uniqueness of lifts, since `J` pulls back to an invertible ideal on `Bl_{JL}` (`HironakaIsInvertible.of_mul`).

For `b : Bl_I X → X`, an ideal `J′` upstairs and the exceptional ideal `E` (`I.exceptionalDivisor`), `descendCenter I J' m` is `I^m ∩ b_*(J′E^m)`, with `map` denoting scheme-theoretic image of the subscheme ideal. Its pullback is contained in `J′E^m` by the map/comap adjunction. If equality holds, `support_mul_descendCenter` computes the support of the product with `I` as `V(I) ∪ b(V(J′))`, using the unique preimage off `V(I)`. For quasi-compact `f`, `mem_ideal_map_iff_of_le_iSup` tests membership in `(L.map f)(U)`, `U` affine, on affine opens covering `f⁻¹U`.

`affineBlowUpAlgebra_span_eq_adjoin` uses a spanning set of `I` to generate the chart algebra by its corresponding fractions. This gives finite type for finitely generated ideals, hence Noetherian chart rings over Noetherian rings. Covering by these charts yields `blowUp.isLocallyNoetherian`; `blowUp.isNoetherian` also uses quasi-compactness from properness.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Composite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
