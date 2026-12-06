# Birational transform of logarithmic derivatives

Module `Hironaka.Algebra.Local.TransformLogDeriv`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a regular local ℚ-algebra with regular coordinates, center P = (x₀, …, xᵣ) and pivot xᵣ. The operator `chartDlog` on the chart ring adjoins to an ideal J the images under yₕ∂′ₕ and the ∂′ᵢ for i ≠ h; `chartDlogpow` is its iterate. These are the indicated coordinate derivations, without assuming that the chart ring is local.

For h < r and I ⊆ Pᵐ⁺ʲ, `transform_Dlogpow_le_chartDlogpow` proves

Tₘ(DₕʲI) ⊆ (D′ₕ)ʲ(Tₘ₊ⱼI),

where Dₕʲ is the j-fold derivative ideal of R logarithmic along xₕ = 0 (`Dlogpow`) and D′ₕ is `chartDlog`.
In the one-step lemma `transform_Dlog_le_chartDlog`, one checks each type of generator: f gives yᵣTₘ₊₁(f), xₕ∂ₕf gives yᵣyₕ∂′ₕTₘ₊₁(f), and the pivot derivative contributes the same logarithmic generator inside its sum. The map Tₘ is additive and R-linear on Pᵐ, so `transformPreimage` allows the check on generators. Lower the mark by one at each induction step.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/TransformLogDeriv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
