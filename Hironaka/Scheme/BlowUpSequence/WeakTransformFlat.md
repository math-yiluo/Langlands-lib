# The weak transform along a flat pull-back of order sequences

Module `Hironaka.Scheme.BlowUpSequence.WeakTransformFlat`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X and Y be smooth of fixed relative dimensions over possibly different characteristic-zero fields. If a center on X and its inverse image on Y are smooth over the respective fields, and the original ideal and its inverse image have the same exact generic center order m, then `weakTransform_comap_of_orderAlong_of_flat` commutes weak transform with inverse image along the induced blow-up map. Despite its name, this one-step statement needs no flatness of the map Y → X: both weak transforms are marked transforms of mark m, and exceptional divisibility gives their inverse-image identity.

For flat Y → X, `weakTransformSeq_pullback_of_isOrderSeq` proves the stagewise identity if both the original and pulled-back sequences have order m over their respective fields. The proof iterates the one-step identity, using flatness of the induced maps and flat base change for the transformed boundary. It does not deduce the order of the pulled-back sequence from flatness alone.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/WeakTransformFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
