# The renumbering across one blow-up

Module `Hironaka.Resolution.Algebraic.Monomial.Restrict.Extend`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Suppose `Rel ρ σ D P` relates two monomial states by strictly monotone renumberings ρ of components and σ of labels. Let D be blown up along a centre S_D and P along a centre S whose faces in the nerve of P are exactly the ρ-images of the faces of S_D. Then `extendComp` sends the fresh component for a face of S_D to the fresh component for its image in S, keeping ρ on the old range. `extendLabel` similarly preserves σ on old labels and matches the two fresh labels.

`Rel.blowUp`: if moreover S_D lies in the nerve of D and all faces of S are nonempty, then `Rel (extendComp …) (extendLabel σ D P)` holds between the two blown-up states. Increasing component renumbering preserves the lexicographic ranks that allocate the fresh indices; the new exponents agree because the corresponding faces have the same totals. `blowUp_nerve_extend` checks separately that surviving old faces and newly inserted exceptional faces map to the expected faces, using the center-filter hypothesis.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Restrict/Extend.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
