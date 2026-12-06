# Smooth pull-back of a reduced closed subscheme is reduced

Module `Hironaka.Resolution.Algebraic.Smooth.GeometricallyReduced`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The instance `geometricallyReduced_of_smooth` makes every smooth morphism geometrically reduced: a base change to the spectrum of a field is smooth, so its local rings are regular, hence domains, hence reduced. No characteristic assumption is made.

`isReduced_subscheme_of_radical_eq_self`: a radical ideal sheaf cuts out a reduced closed subscheme, its stalks being quotients by radical stalk ideals.

`isReduced_comap_subscheme_of_smooth`: for a smooth `h : Y ⟶ X` with `X` a Noetherian space and `I` an ideal sheaf whose subscheme is reduced, the subscheme of `I.comap h` is reduced. It is the fibre product `V(I) ×_X Y`, the source of a flat, geometrically reduced morphism to the reduced `V(I)`, which has finitely many irreducible components (Mathlib's `GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents`).

`comap_vanishingIdeal_of_smooth`: under the same hypotheses on `X` and `h`, `(vanishingIdeal S).comap h = vanishingIdeal (h⁻¹ S)` for a closed set `S`; the pulled-back ideal is radical by the previous result, and the two ideals have the same support.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Smooth/GeometricallyReduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
