# The transform of a derivative in the chart of a blow-up: the identities

Module `Hironaka.Algebra.Local.BlowUpLiftTransform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let P be the center ideal of a chart of a commutative k-algebra R. For δ a k-derivation, its chart lift δ′ = `Derivation.blowupLift` restricts on the image of R to xᵣδ (`Derivation.blowupLift_algebraMap`), so it sends the exceptional coordinate y = φ(xᵣ) into the ideal (y) (`Derivation.blowupLift_exc`).

Write Tₘ for the transform with mark m. If f ∈ Pᵐ⁺¹, `Derivation.transformElem_derivation` gives Tₘ(δf) = δ′(Tₘ₊₁(f)) + (m+1)φ(δxᵣ)Tₘ₊₁(f), where φ is the chart map. Differentiate φ(f) = φ(xᵣ)ᵐ⁺¹Tₘ₊₁(f) in the localization. For I ⊆ Pᵐ⁺¹, this identity on derivative generators, followed by cancellation of the exceptional factor, proves Tₘ(D(I)) ⊆ D(Tₘ₊₁(I)), where D is the derivative ideal over all k-derivations (of R, resp. of the chart ring) (`Derivation.transformIdeal_derivative_le`). The marking drops by one and the theorem does not assert the reverse inclusion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/BlowUpLiftTransform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
