# An étale criterion through the Jacobi–Zariski sequence

Module `Hironaka.Algebra.Smooth.EtaleCriterion`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a tower of commutative algebras k → A → S, let u : S ⊗_A Ω_{A/k} → Ω_{S/k} be the map on differentials. Surjectivity of u gives formal unramifiedness over A (`formallyUnramified_of_surjective_mapBaseChange`) by the exact sequence ending in Ω_{S/A}. When S is formally smooth over k and u is bijective, `formallySmooth_of_bijective_mapBaseChange` also gives formal smoothness over A: Jacobi–Zariski exactness and injectivity of u force H₁ of the relative cotangent complex to vanish, and the relative differential module is zero. With S finitely presented and A finite type over k, `etale_of_bijective_mapBaseChange` concludes étaleness using finite presentation over A.

If the nonzero, smooth k-algebra S has finite free differentials of rank n, `etale_aeval_of_span_eq_top` applies to k[T₁, …, Tₙ] → S when the differentials of the images generate. The map u sends the polynomial basis to those differentials, and surjectivity between finite free modules of the same rank gives bijectivity.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Smooth/EtaleCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
