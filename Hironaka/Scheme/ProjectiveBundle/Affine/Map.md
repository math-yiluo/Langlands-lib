# Functoriality of the projective bundle of a module

Module `Hironaka.Scheme.ProjectiveBundle.Affine.Map`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The symmetric algebra maps induced by identity and composition of semilinear maps satisfy `gradedMap_eq_id` and `gradedMap_eq_comp`, by checking scalars and degree-one module elements. The contravariant Proj maps then give `map_eq_id` and `map_eq_comp` for affine projective bundles, with the spanning witnesses for the maps involved. The order of composition on schemes is reversed relative to the module maps.

The lemma `map_π` identifies the two composites P(N) → Spec R, through P(M) and through Spec S, by the map on degree zero. The corresponding `mapHom_eq_id`, `mapHom_eq_comp` and `mapHom_π` are stated for morphisms of bundled rings.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ProjectiveBundle/Affine/Map.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
