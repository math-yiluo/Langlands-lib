# Dual derivations at a closed point span the derivations

Module `Hironaka.Scheme.IdealSheaf.Derivative.DualSpans`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of relative dimension n over a characteristic-zero field k and x a closed point. Given n elements yᵢ of the stalk and derivations ∂ᵢ satisfying ∂ᵢ(yⱼ) = δᵢⱼ, `forall_derivation_eq_sum_of_isClosed` writes every k-derivation δ as the sum of δ(yᵢ)∂ᵢ. The dual evaluations prove independence of the differential classes in the residue-field fiber of the module of Kähler differentials. That fiber has dimension n, so the classes are a basis. Since the differentials of the stalk form a finite flat module, Nakayama (`Module.exists_basis_of_basis_baseChange`) lifts this to the basis dyᵢ of the differentials themselves, and the ∂ᵢ are the corresponding coordinate functionals. The closed-point and length hypotheses give the rank count; dual evaluations alone do not give spanning. The yᵢ need not vanish at x or generate the maximal ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/DualSpans.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
