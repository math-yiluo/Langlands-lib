# The Cohen isomorphism over the ground field

Module `Hironaka.Algebra.Local.CoefficientFieldOver`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be Noetherian local over a characteristic-zero field k, with completion R̂ and residue field K. The canonical residue-field isomorphism for completion respects k. Formal smoothness of K over k, obtained from a transcendence basis and separability of the algebraic extension, lifts this isomorphism to a k-algebra coefficient section σ : K → R̂ (`IsLocalRing.exists_coefficientField_over`).

Given such a section and a tuple x of length d generating the maximal ideal, with d = dim R, `IsLocalRing.cohenAlgEquivOver` identifies K⟦X₁,…,X_d⟧ and R̂ over k, sending Xᵢ to the completed image of xᵢ and constants by σ. The ring equivalence respects k because σ does. For two tuples satisfying the same generation and dimension conditions, use the same coefficient section in both equivalences and compose to get an automorphism of R̂ sending the completed x′ᵢ to xᵢ (`IsLocalRing.exists_algEquiv_of_regularSystems`). The automorphism is on the completion, not on R itself.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CoefficientFieldOver.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
