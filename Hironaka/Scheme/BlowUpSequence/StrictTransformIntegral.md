# The strict transform of an integral closed subscheme stays integral off the centers

Module `Hironaka.Scheme.BlowUpSequence.StrictTransformIntegral`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The projection from a blow-up is an isomorphism off the center, so there it reflects specialization and has singleton fibers. If X is locally Noetherian and a generic point of V(J) is not in the center V(D), `isGenericPoint_strictTransform` lifts it to a generic point of the strict transform. The proof uses the closure description of the strict-transform support and the projection isomorphism on the open complement. Together with reducedness of the strict transform of a reduced subscheme this gives `isIntegral_strictTransform_subscheme` for integral V(J) when D is not contained in J as an ideal. Reducedness of V(J) is what lets the noncontainment of ideals rule out set-theoretic containment in the center.

The theorems `isIntegral_strictTransformSeq` and `exists_isGenericPoint_strictTransformSeq` iterate these arguments, using local Noetherianity of the stages. The former starts with integral V(J), the latter with reduced V(J) and a given generic point; each requires that no earlier center contain the strict transform as a closed subscheme. The latter gives uniqueness over the original generic point in the whole ambient stage. With noncontainment also at the current step, `notMem_center_support_of_stageMap_eq` shows that the center has no point over that generic point.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/StrictTransformIntegral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
