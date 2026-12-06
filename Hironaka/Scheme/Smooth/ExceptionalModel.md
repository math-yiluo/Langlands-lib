# The exceptional divisor of the model blow-up is smooth

Module `Hironaka.Scheme.Smooth.ExceptionalModel`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The isomorphism `specQuotientToSubscheme` identifies Spec(R/I) with the closed subscheme of the affine ideal sheaf, since the two closed immersions have the same kernel. This lets the lemmas for properties respecting isomorphisms replace affine subscheme maps by spectra of quotient ring maps. The analogous transport along an isomorphism follows from the pullback square of a closed immersion.

For the coordinate-subspace blow-up of affine n-space over a ring A, `exceptionalCover` restricts the cover by the charts U_j, j < r, to the exceptional divisor. In the j-th chart the divisor is defined by the j-th chart variable, so its quotient is polynomial in the remaining n−1 variables. This proves `smoothOfRelativeDimension_exceptionalIdeal_modelBlowUp` over Spec A by source locality. For r ≤ n, the chart map over the coordinate subspace has the r−1 ratio coordinates freely adjoined: the center coordinates vanish, and the coordinates outside the center remain unchanged. Hence `smoothOfRelativeDimension_subschemeMap_exceptionalIdeal_modelBlowUp` gives dimension r−1 over the center. The two conclusions transfer to the glued coordinate-subspace blow-up over a field k using its isomorphism with the affine model (`smoothOfRelativeDimension_exceptional_coordinateSubspace` over k, and `smoothOfRelativeDimension_subschemeMap_exceptional_coordinateSubspace` over L for r ≤ n).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/ExceptionalModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
