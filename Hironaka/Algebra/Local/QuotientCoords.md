# The hypersurface `x₁ = 0` as a coordinate ring

Module `Hironaka.Algebra.Local.QuotientCoords`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a commutative k-algebra R and a k-derivation δ preserving an ideal J, `Derivation.quotientOfMapLE` descends it to R/J. The descended linear map sends the class f̄ of f to the class of δf; Leibniz is checked on lifts.

In a regular local ℚ-algebra with a system of k + 1 regular coordinates, fix one coordinate xᵢ₀ (index i₀). The quotient R/(xᵢ₀) is regular local of dimension k, by putting xᵢ₀ first and applying the regular-parameter quotient theorem. The other coordinate classes generate its maximal ideal. A tangential partial derivative preserves (xᵢ₀) by Leibniz because it kills xᵢ₀, so it induces a derivative `quotientPderiv`. The classes and these induced derivations form `RegularCoords.quotientCoords`; their coordinate identities and commutation are checked on lifts. The exact differentiation–restriction identity is `quotientCoords_pderiv_mk`, with the indexing map skipping i₀.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/QuotientCoords.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
