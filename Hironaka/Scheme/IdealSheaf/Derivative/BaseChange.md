# The derivative ideal under a change of the base field

Module `Hironaka.Scheme.IdealSheaf.Derivative.BaseChange`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a pushout B of k-algebras A and L, `Derivation.exists_extension_of_isPushout` extends a k-derivation of A to an L-derivation of B. The proof tensors the functional on Kähler differentials along A → B and uses base change for differentials. This proves `Ideal.map_derivative_le_derivative_map_of_isPushout`. In the opposite direction, `Ideal.derivative_map_le_map_derivative_of_restrictScalars` uses formal smoothness of A → B and finite projectivity of the module of differentials of A over k: L-derivations are among the k-derivations after restricting scalars, and the k-derivative ideal commutes with that formally smooth map.

For a field extension k → L with k of characteristic zero and X smooth over k, let p : X_L → X be the base change. Theorem `Scheme.IdealSheafData.derivative_comap_of_isPullback_specMap` gives D_L(p⁎I) = p⁎D_k(I). One inclusion uses formal smoothness of the map on stalks, the other the pushout of coordinate rings on the inverse image of an affine open. The section and stalk scalar structures are identified via the commutative base-change square. The iterate identity `derivativeIter_comap_of_isPullback_specMap` follows by induction.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
