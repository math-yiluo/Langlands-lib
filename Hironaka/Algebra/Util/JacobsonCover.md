# Covering a closed set by neighbourhoods of its closed points

Module `Hironaka.Algebra.Util.JacobsonCover`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In a Jacobson space X, `exists_isClosed_singleton_mem_specializes` shows that every x in a closed subset S specializes to a point p ∈ S with {p} closed in X. Apply the Jacobson property to the nonempty closed subset the closure of {x}, contained in S. `subset_iUnion_of_isOpen_of_closedPoints` then proves that open neighborhoods Oₚ ⊆ X of all such closed points cover S: any open neighborhood of a specialization of x contains x. The theorem gives a cover, not a finite subcover.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Util/JacobsonCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
