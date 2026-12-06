# Two embeddings into affine space are conjugate by an automorphism

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Lemma39`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed immersion i₁ : X ↪ affine n-space and a map i₂ : X → affine m-space, both over k, `exists_polynomialMap_comp_eq` extends i₂ along i₁ by lifting its coordinate functions through the surjection on global functions. Equalities of maps into affine space are checked on constants and coordinate functions (`hom_ext_affineSpace`); the constants agree because both maps are over k.

If both maps are closed immersions over k, `exists_aut_conj_embeddings` proves that their two coordinate stabilizations into affine (n + m)-space are conjugate by an automorphism over k. The two polynomial extensions give separate shears sending the respective stabilized maps to `prodEmb i₁ i₂`. Composing the first shear with the inverse of the second gives the conjugacy in Kollár’s Lemma 39.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Lemma39.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
