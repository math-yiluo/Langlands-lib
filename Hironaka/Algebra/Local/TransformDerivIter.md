# Iterated derivatives of a transform along a divided coordinate

Module `Hironaka.Algebra.Local.TransformDerivIter`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In a regular local ℚ-algebra with regular coordinates, let P = (x₀, …, xᵣ) be the center and write Tₘ(f) for the controlled transform in the chart with pivot xᵣ. For h < r, f ∈ Pᵐ and j ≤ m, `iterate_chartDerivRing_transformElem` proves (∂′ₕ)ʲ Tₘ(f) = Tₘ₋ⱼ((∂ₕ)ʲ f), including membership of the differentiated element in Pᵐ⁻ʲ. Induction uses the one-step derivative identity on the chart with the mark lowered by one each time. The pivot and coordinates outside the center are not covered by this identity.

If I ⊆ Pᵐ and f ∈ I, `iterate_chartDerivRing_transformElem_mem` puts this element in the controlled transform of DʲI at mark m − j, since the iterated source derivative belongs to DʲI. This is stated only for the generators Tₘ(f), f ∈ I, not for arbitrary elements of Tₘ(I).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/TransformDerivIter.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
