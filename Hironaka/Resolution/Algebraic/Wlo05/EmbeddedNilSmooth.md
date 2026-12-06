# The initial invariant of a smooth `Y`

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedNilSmooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`componentIdeals_eq_image_univ` identifies the tracked ideals with the finite family of reduced component ideals, and `componentFamily_component_injective` uses uniqueness of component generic points to avoid multiplicity in the product. When the closed subscheme is regular, `prod_componentIdeals_eq` recovers its defining ideal as their product and `pairwise_disjoint_componentIdeals` shows their supports are pairwise disjoint.

For a smooth closed subscheme over the characteristic-zero field and an empty boundary, `invariant_componentIdeals` obtains the initial isolation invariant using regularity of the subscheme and its quotient stalks. Assuming `Core k`, `bed_eq_nil_of_smooth_of_core` applies the length-zero result for the invariant and identifies the sequence with `nil`. This lemma is conditional on the first-center theorem and does not assert emptiness of the unmodified mark-one sequence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedNilSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
