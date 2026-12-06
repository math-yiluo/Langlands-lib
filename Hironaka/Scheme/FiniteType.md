# Morphisms of finite type

Module `Hironaka.Scheme.FiniteType`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The instance `FiniteType.of_locallyOfFiniteType_of_quasiCompact` equips a scheme morphism with `FiniteType` whenever local finite type and quasi-compactness are both available. It fills the two fields of the bundled property by typeclass inference. The file also attaches `mk_iff` to the class, which generates `finiteType_iff`, the equivalence of `FiniteType f` with the conjunction of the two properties.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/FiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
