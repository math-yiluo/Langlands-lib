# Coordinates on the local ring of the chart at its origin

Module `Hironaka.Algebra.Local.ChartCoords`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let c be regular coordinates on a regular local ℚ-algebra. Their extensions to R[1/xᵣ] commute by uniqueness of localization of derivations. For the transformed derivatives, the commutator calculation uses the product rule for two scalar multiples of commuting derivations, together with the explicit chart formulas (`IsLocalRing.RegularCoords.chartDeriv_commutator`). The resulting operators commute on the chart ring and take the Kronecker-delta values on its chart coordinates.

`IsLocalRing.RegularCoords.chartCoords` equips the localization at the chart origin with regular coordinates, using the images of the chart generators as parameters and extending the commuting chart derivations. The regular-local, generation and dimension statements for that localization supply the other fields of the coordinate structure. `IsLocalRing.RegularCoords.exists_chartCoords` states the construction existentially and identifies each localized derivative on an element of the chart ring with the image of its chart derivative.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/ChartCoords.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
