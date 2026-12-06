# All components of a reduced equidimensional scheme are absorbed at the same index

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.EqualAbsorbingIndex`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`componentIndex` is the first index of ambient principalization whose center contains the strict transform of a given reduced irreducible component, defaulting to the sequence length. In characteristic zero, for a reduced Noetherian scheme locally of finite type with admissible embedding and smooth locus of fixed relative dimension, `componentIndex_le` compares the indices of any two components. A strict inequality would give a center meeting the strict transform above the generic point of one component and not above that of the other. Passing to closed points in the smooth locus and comparing through étale transport contradicts the different incidence. Interchanging the components gives `componentIndex_eq`.

`centerContains_iff_forall_component` identifies scheme-theoretic containment of the strict transform of the whole reduced scheme with containment of all component transforms. Their supports form a finite union, and reducedness upgrades support containment to ideal inclusion. Thus `firstCenterIndex_eq_componentIndex` identifies the global stopping index with that of each component; this equality does not by itself assert that the index is strictly below the sequence length.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/EqualAbsorbingIndex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
