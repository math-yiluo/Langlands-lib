# The chart logarithmic derivations are logarithmic along the strict transform

Module `Hironaka.Algebra.Local.ChartLogDerivations`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let c be regular coordinates on a regular local ℚ-algebra R. For a compatible algebra tower k → R → R′, k-linearity of the original coordinate derivations allows the chart derivations to be viewed over k (`IsLocalRing.RegularCoords.chartDerivRingOver`).

For a chart element g, `IsLocalRing.RegularCoords.chartSat` is the saturation of (g) by the exceptional coordinate yᵣ. An element z belongs to it exactly when yᵣⁱz ∈ (g) for some i. A derivation preserves it if it sends g into the saturation: apply Leibniz to yᵣⁱz = ag, subtract the term with a factor z, and use saturation to remove yᵣⁱ (`IsLocalRing.RegularCoords.preservesIdeal_chartSat_of_apply_mem`).

For h < r and g the image of xₕ = xᵣyₕ in the chart, the derivations yₕ∂′ₕ and ∂′ᵢ for i ≠ h preserve that saturated ideal. The coordinate logarithmic operator and its iterates are therefore contained in the corresponding logarithmic derivative ideals over k (`IsLocalRing.RegularCoords.chartDlog_le_logDerivative`, `IsLocalRing.RegularCoords.chartDlogpow_le_logDerivativeIter`). No equality is asserted.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/ChartLogDerivations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
