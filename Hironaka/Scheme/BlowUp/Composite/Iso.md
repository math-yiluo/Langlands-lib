# The composite of two blow-ups is one blow-up

Module `Hironaka.Scheme.BlowUp.Composite.Iso`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

If the descended center `K_m = descendCenter I J' m` satisfies `b^*K_m = J′E^m` on `b : Bl_I X → X` with exceptional ideal `E`, `blowUp.exists_iso_of_comap_descendCenter_eq` identifies `Bl_{J′}(Bl_I X)` with `Bl_{I K_m} X` over `X`. It compares the blowup of the product downstairs with the iterated blowup along the pulled-back second factor, then removes the invertible factor `E^m`. Uniqueness is of the morphism over `X` in the displayed direction. `blowUp.exists_iso_mul_isInvertible` gives the inverse-direction comparison for an invertible factor as well.

For Noetherian `X`, `blowUp.exists_comp_iso` uses the existence of a sufficiently large `m` to obtain a single ideal defining the composite blowup. Its support is `V(I) ∪ b(V(J′))`. It does not identify the composite with the blowup of `K_m` alone.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Composite/Iso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
