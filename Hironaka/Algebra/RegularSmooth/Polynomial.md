# Differentials and regularity of a localized polynomial ring

Module `Hironaka.Algebra.RegularSmooth.Polynomial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For A = k[Xᵢ : i ∈ ι] over a commutative ring, `mvPolynomialBasis_repr_D_apply` identifies the i-th coordinate of df in the basis dXᵢ with ∂ᵢf. The two derivations agree on variables and hence on polynomials. For a prime Q, `mvPolynomialLocalizationBasis` localizes this basis to Ω_{A_Q/k}. After tensoring with κ(Q), `residueFieldTensorMvPolynomialLocalizationBasis_repr_tmul_D` reads the coordinates of 1 ⊗ df as the reductions of ∂ᵢf in the residue field. These formulas follow by transporting the basis along localization and then scalar extension.

Separately, `MvPolynomial.isRegularLocalRing_localization_atPrime` gives regularity of A_Q when k is a field and ι is finite.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/Polynomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
