# The order of a polynomial at a point is at most its degree

Module `Hironaka.Algebra.Local.PolynomialOrder`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let K be a field, A = K[Xᵢ : i ∈ σ] in finitely many variables, and 𝔮 a prime of A. For P ≠ 0, `ordElem_algebraMap_le_totalDegree` bounds the order of P in A_𝔮 by its total degree. No characteristic-zero or rational-point hypothesis is imposed.

Set L = Frac(A/𝔮) and let aᵢ ∈ L be the images of the variables. Substitution Xᵢ ↦ aᵢ + Yᵢ has constant term equal to reduction into L, so it extends to a local map A_𝔮 → L⟦Y⟧. Element order cannot decrease under a local map (`ordElem_le_ordElem_map`). Translation is invertible over L, so the resulting polynomial is nonzero, and `totalDegree_eval₂Hom_add_le` bounds its degree by that of P. Its power-series order is the least total degree of a monomial with nonzero coefficient, hence no greater than its degree (`order_coe_le_totalDegree`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/PolynomialOrder.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
