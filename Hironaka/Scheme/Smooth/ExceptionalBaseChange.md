# The exceptional divisor under a flat base change

Module `Hironaka.Scheme.Smooth.ExceptionalBaseChange`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For any base map h, `comap_π_comap_eq_comap_blowUpMap` identifies the exceptional ideal on the blow-up of the inverse-image center with inverse image of the original exceptional ideal along the canonical blow-up map. This follows from commutativity over the base and functoriality of ideal inverse image. When h is flat, `isPullback_exceptionalMap_of_flat` makes the square of exceptional-divisor morphisms to their centers cartesian, by pasting the flat blow-up square with the closed-subscheme pullback squares.

Every morphism to Spec k is flat (`flat_of_field`, checked stalkwise). A field extension K/k therefore gives a flat base change on the ambient scheme, preserves the smooth relative dimensions of ambient scheme and center, and gives a surjective, flat, quasi-compact map Z_K → Z on the centers (`fpqcCover_subschemeMap_comap_fst`). For X smooth of relative dimension n over a field k and Z smooth of relative dimension n−r with r ≤ n, `smoothOfRelativeDimension_subschemeMap_exceptional_of_descendsAlong` shows that the map F → Z from the exceptional divisor to the center is smooth of relative dimension r−1, by applying the perfect-field result over the algebraic closure of k. It assumes fpqc descent of smoothness of relative dimension r−1 as an explicit premise; the proof uses that premise on the cartesian square above.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/ExceptionalBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
