# Restriction maps of a sheaf of modules

Module `Hironaka.Scheme.Modules.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a sheaf of modules F and an inclusion U ⊆ V of opens of X, `restrictionMap` packages restriction Γ(F,V) → Γ(F,U) as a semilinear map over the ring restriction Γ(X,V) → Γ(X,U). Additivity and compatibility with this change of scalars are inherited from the presheaf of modules.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Modules/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
