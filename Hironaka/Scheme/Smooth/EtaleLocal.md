# Smooth schemes are étale-locally affine spaces

Module `Hironaka.Scheme.Smooth.EtaleLocal`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The theorem `exists_affineOpen_germ_eq` represents a finite tuple of germs at x by sections on a common affine neighborhood inside a specified one. Each germ comes from a section on some open inside V containing x, and a basic open of V containing x inside all of these opens carries the restrictions of all the sections.

For X smooth over k of relative dimension n, `free_kaehlerDifferential_stalk` shows that Ω(𝒪_{X,x}/k) is free of rank n, as the localization of Ω(Γ(U)/k) on a standard smooth affine open U ∋ x, and `finrank_residueField_tensor_kaehler_stalk` gives rank n after tensoring with the residue field. In `exists_basis_tensor_kaehler_stalk` one selects a basis from the spanning set of differentials of actual stalk elements. Lifting these elements to sections and shrinking by the étale criterion gives `exists_etale_toAffineSpace` at any point. The chosen elements need not all belong to the maximal ideal, nor is the point required to be closed.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/EtaleLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
