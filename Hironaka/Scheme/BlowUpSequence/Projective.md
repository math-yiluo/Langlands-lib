# The composite of a succession of blow-ups is projective

Module `Hironaka.Scheme.BlowUpSequence.Projective`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a blowup sequence on a Noetherian scheme, `isProjective_composite` proves that its composite morphism is `HironakaIsProjective`. It identifies the sequence's last stage over the base with a single blowup and transports projectivity of the latter along that isomorphism. It uses the Noetherian hypothesis of the single-center comparison [Sta, Tag 080B] and projectivity of a blowup [Sta, Tag 02NS]. `HironakaIsProjective` is this library's own class (a closed immersion into the projective bundle of a quasi-coherent module of finite type, followed by its projection), not a Mathlib notion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Projective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
