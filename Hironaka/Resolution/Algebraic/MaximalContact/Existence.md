# Local existence of hypersurfaces of maximal contact

Module `Hironaka.Resolution.Algebraic.MaximalContact.Existence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of fixed relative dimension over a characteristic-zero field, with finite maximum order m for I. `exists_opens_principal_isSmoothDivisor_isMaximalContact` produces near every point an open and a section h whose principal ideal is a smooth divisor and satisfies the static maximal-contact condition. At a point of order m with m > 0, the maximal-contact derivative ideal has order one, so a local section of that ideal has order-one germ. Its nonzero differential yields a smooth hypersurface after shrinking, and its membership in the derivative ideal gives static contact. Below order m the derivative ideal is locally the unit ideal and the section 1 gives the empty divisor. The construction also allows this choice when m = 0.

`exists_opens_isSmoothDivisor_isDynamicMaximalContact` requires m ≥ 1 and adds the dynamic condition. It applies the center-containment theorem to each further open and its exact-order sequence. No nonvanishing assumption on the restriction of I to the hypersurface is needed for existence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
