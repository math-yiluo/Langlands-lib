# Hironaka's `J(m)`: `K_m.comap b = J' · E^m` for `m` large

Module `Hironaka.Scheme.BlowUp.Composite.Main`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For `X` Noetherian, `exists_comap_descendCenter_eq` proves that the pullback of `K_m = I^m ∩ b_*(J′E^m)` along the blowup `b` of `I` is `J′E^m` for every sufficiently large `m`. The easy inclusion holds by adjunction. For the converse choose a finite affine cover of `X`, then finite generators for `I` on each member, making a finite chart cover of the blowup. The chartwise bound applies to each chart, and one bound dominates them all. `comap_chart_le_of_ideal_le` transports the ring inclusion to the ideal sheaves; the inclusions on the chart cover imply the global one. The bound may depend on both ideals.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Composite/Main.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
