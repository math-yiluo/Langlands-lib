# Taylor expansion and Krull's intersection theorem, in the form needed

Module `Hironaka.Algebra.Local.Taylor`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The commuting coordinate derivatives define ∂ᵅ on polynomials (`pderivPow`) and on power series (`pderivPowSeries`). The coefficient denominator is α! = ∏ᵢ αᵢ! (`multiFactorial`). If P is a polynomial over A and g, b lie in an A-algebra that is also a ℚ-algebra, `taylor_aeval_add` gives P(g + b) = ∑_α (∂ᵅP)(g) bᵅ/α!, summed over any componentwise box bounding the support of P. The monomial calculation uses the binomial theorem and falling factorials; derivatives outside the monomial's own box vanish.

For K a characteristic-zero field, f ∈ K⟦X⟧ in finitely many variables and bᵢ ∈ 𝔪, `substAlgHom_add_sub_taylor_mem` gives the analogous formula for f(X + b) modulo 𝔪ˢ⁺¹, summing over |α| ≤ s. Apply polynomial Taylor to the truncation through degree s; derivatives of order |α| lose at most that much order and bᵅ restores it. Terms of larger total degree already lie in 𝔪ˢ⁺¹. A shift Xᵢ ↦ Xᵢ + qb has the single-variable form `substAlgHom_shift_sub_taylor_mem`. Separately, `iInf_sup_pow_eq` proves I = ⋂ₛ (I + 𝔪ˢ) for a Noetherian local ring by Krull intersection on R/I.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Taylor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
