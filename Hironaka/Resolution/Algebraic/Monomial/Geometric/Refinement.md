# The refinement of a piece family along a smooth morphism

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Refinement`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`RefinesAlongW` retains the parent, exponent, inverse-image decomposition and disjointness conditions of `RefinesAlong` without its label conditions. A face of the refining family injects into its parent face, since two distinct children of one parent cannot meet. Conversely, a point over a parent face selects simultaneous children realizing that face. Thus `refines_toState` gives refinement of the state restricted to faces meeting the image, and `refines_toState_of_surjective` compares with the full nerve when the map is surjective.

Let f : X → Spec k be smooth, h : Y → X flat, and Φ a piece family realizing an SNC boundary E. With h⁻¹E SNC, `refinesAlong_ofDivisorFamily` shows that the family of irreducible components of the members of h⁻¹E (`ofDivisorFamily` with exponent `Φ.exponentAt ∘ h`) refines Φ along h, the parent `parentOf` of a component being the unique piece through the image of its generic point: that image is a generic point of the parent member, since flat morphisms are generalizing, and the child inherits the label and exponent there. `exists_refinesAlong_of_flat` (Y Noetherian, h⁻¹E SNC) concludes that some Φ' refines Φ along h and realizes h⁻¹E through the same labels. `exists_refinesAlong` gives the same for h smooth, k perfect and h ≫ f quasi-compact, which supply the SNC and Noetherian hypotheses. `sub_restrictState` and `mem_nerve_restrictState` describe the restricted state as a substate whose nerve is the faces meeting the image of h.

`monomial_comap_exponentAt`: for k perfect, f and h smooth, f and h ≫ f quasi-compact, and any Φ' refining Φ along h and realizing h⁻¹E, the marked monomial ideal of Φ' is the pull-back of that of Φ. The proof compares stalks: the component of h⁻¹Eⁱ through a point maps to the component of Eⁱ through its image, with the same exponent.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Refinement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
