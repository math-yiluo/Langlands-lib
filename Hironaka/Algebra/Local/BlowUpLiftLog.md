# The blow-up lift of a logarithmic derivation

Module `Hironaka.Algebra.Local.BlowUpLiftLog`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a commutative k-algebra R, an ideal J of R and the chart R′ = R[xᵢ/xᵣ] ⊆ R[1/xᵣ] with exceptional coordinate y = xᵣ, a k-derivation δ of R preserving J lifts to the derivation δ′ = `Derivation.blowupLift` of R′, which preserves the extension JR′ (`Derivation.blowupLift_preservesIdeal_map`). The lift carries yⁱ into (yⁱ) by the power rule. If yⁱz ∈ JR′, differentiating this product and subtracting the term zδ′(yⁱ) shows that yⁱδ′(z) still lies in JR′. Thus δ′ preserves the saturation ⋃ᵢ(JR′ : yⁱ) (`Derivation.blowupLift_preservesIdeal_saturation`).

Let P be the chart center ideal. For I ⊆ Pᵐ⁺¹, `Derivation.transformIdeal_logDerivative_le` puts the mark-m transform of D(−log J)(I) inside the logarithmic derivative of the mark-(m+1) transform of I, taken relative to the saturated ideal. The proof checks the generators with the transform identity and cancels yᵐ in the chart. This is an inclusion for one chart and one derivative, with J an arbitrary ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/BlowUpLiftLog.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
