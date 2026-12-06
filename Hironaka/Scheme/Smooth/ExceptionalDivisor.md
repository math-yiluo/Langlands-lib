# The exceptional divisor of a smooth blow-up is smooth

Module `Hironaka.Scheme.Smooth.ExceptionalDivisor`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over any open U of X, the map from the blow-up of the restricted center to the ambient blow-up is an open immersion. The exceptional ideal restricts to the exceptional ideal of that blow-up (`comap_restrictHom`), and `exceptionalRestrictPiece` embeds the corresponding exceptional subscheme as the inverse image over U. The cartesian square and point lifting show that every exceptional point projecting into U lies in this piece.

For k perfect, X smooth of relative dimension n over k and the center smooth of relative dimension n−r with r ≤ n, `exceptionalDivisorCover` uses adapted coordinate neighborhoods at closed points of the center. The Jacobson covering argument ensures these neighborhoods cover the center, so their exceptional pieces cover the entire exceptional divisor. On each piece the chart results give the relative dimensions, and since smoothness of a given relative dimension is Zariski-local on the source, `smoothOfRelativeDimension_exceptional` makes F smooth of relative dimension n−1 over k (`smooth_exceptional` drops the dimension) and `smoothOfRelativeDimension_subschemeMap_exceptional` makes F → Z smooth of relative dimension r−1. By base change, `smoothOfRelativeDimension_fiberToSpecResidueField_exceptional` gives the same for each fiber of F → Z over Spec κ(z).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/ExceptionalDivisor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
