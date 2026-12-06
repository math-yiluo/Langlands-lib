# Renumbering of a piece family

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Congruence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`PieceFamily.Rel Φ ρ σ Φ′` describes renumbering the live components by ρ and the live labels by σ. Both maps are strictly increasing on their respective live ranges and land below the target counters. The corresponding pieces and exponents agree, the labels transform by σ, and the target nerve is exactly the image of the source nerve under component renumbering. The relation compares the specified live pieces rather than requiring equality of the ambient counter values. `PieceFamily.Rel.refl` uses the two identity maps.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Congruence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
