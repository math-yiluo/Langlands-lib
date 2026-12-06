# Colon, saturation and strict transform along an isomorphism

Module `Hironaka.Scheme.BlowUp.Transform.TransformIso`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Pullback along an isomorphism preserves colons (`comap_colon_of_isIso`): the general inclusion in one direction applied to the inverse gives the other. With the power and supremum formulas this gives `comap_saturate_of_isIso`. In particular `strictTransformAlong_of_isIso` identifies the strict transform along an isomorphism, with pulled-back center, with the pullback of the original saturation. The formula retains the saturation; it does not assert it has no effect just because the morphism is an isomorphism.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Transform/TransformIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
