# From the stalk of a smooth scheme to Kollár's `K⟦x⟧` computations

Module `Hironaka.Resolution.Algebraic.MaximalContact.FormalEquivBridge`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme smooth of fixed relative dimension over a characteristic-zero field, the residue field at a closed point is algebraic over the ground field. `exists_regularCoords_eq` uses this to construct regular coordinates with any prescribed regular system of parameters, with coordinate derivations that are k-linear and span the k-derivations. It transports an initial coordinate system by the change-of-parameters formula.

For coordinates satisfying these derivation hypotheses, `isMCInvariant_stalk` and `isMCInvariant_adicCompletion` pass geometric maximal-contact invariance to the stalk and its completion, by the stalk and completion identities for derivatives. `completionIdeal_MC_le_maximalIdeal` puts the completed contact ideal in the maximal ideal at points of order at least the positive mark. `cohenAlgEquiv_eq` identifies a power-series chart with the Cohen chart determined by the parameter images and its coefficient field, provided its constants lift the prescribed residues. The comparison fixes the coefficients and variables, hence every power series.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/FormalEquivBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
