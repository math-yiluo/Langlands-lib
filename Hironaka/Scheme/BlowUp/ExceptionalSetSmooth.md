# The exceptional set of a blow-up with smooth centre of positive relative dimension

Module `Hironaka.Scheme.BlowUp.ExceptionalSetSmooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`SmoothOfRelativeDimension.eq_of_nonempty` identifies two smooth relative dimensions of a morphism with nonempty source. Near a point both relative dimensions hold for one standard smooth algebra `Γ(Y, U) → Γ(X, V)_t` with `Γ(X, V)_t` nontrivial, whose Kähler differentials are then free of rank `n` and of rank `m`. `isOpenImmersion_subschemeMap_of_comap` says that for an open immersion `f : Y ⟶ X` and `J = I.comap f`, the induced map `V(J) → V(I)` is an open immersion, being a base change of `f`.

Let `π : B → X` and `Z` be an ideal on `X`. If the induced map from the inverse image closed subscheme to `V(Z)` is smooth of constant relative dimension `m ≥ 1`, `support_comap_subset_exceptionalSet` places every point of the inverse image support in the exceptional set of `π`. If `π` were an open immersion near such a point, its restriction to the closed subscheme would be an open immersion from a nonempty neighborhood. That morphism would have both dimension zero and dimension `m`, a contradiction. The positive-dimension hypothesis is essential to this argument.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/ExceptionalSetSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
