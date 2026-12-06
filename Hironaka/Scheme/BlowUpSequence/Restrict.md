# Restriction of a blow-up sequence to a closed subscheme

Module `Hironaka.Scheme.BlowUpSequence.Restrict`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed immersion j : Y → X and a blow-up sequence S on X, `isClosedImmersion_pullbackStageHom` makes each stage lift a closed immersion, and `ker_pullbackStageHom` identifies its ideal with the iterated strict transform of the ideal of j. The proofs induct on the stages using the corresponding one-step blow-up map and its kernel. For j the inclusion of V(J), `exists_iso_strictTransformSeq` identifies the restricted stage with the subscheme of the transformed ideal, over the ambient stage.

For a closed immersion g and a closed subscheme V(Z) contained in its image, that is ker(g) ≤ Z, `exists_iso_subscheme_comap_of_ker_le` identifies the subscheme of the inverse image ideal of Z with V(Z), compatibly with the inclusions into X, and `map_comap_of_ker_le` gives (g*Z) pushed forward along g equal to Z. Thus `isSmooth_pullback_of_strictTransformSeq_le` shows that the restriction to V(J) of a smooth blow-up sequence over a field is smooth when each center lies in the corresponding strict transform of V(J): each restricted center is isomorphic to the original one over the field. This restriction is along a closed immersion and is not a flat base-change statement.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Restrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
