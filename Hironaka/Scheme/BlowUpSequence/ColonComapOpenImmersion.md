# Inverse image along an open immersion and the colon by any ideal sheaf

Module `Hironaka.Scheme.BlowUpSequence.ColonComapOpenImmersion`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let `M` be a locally Noetherian scheme and `I`, `K` ideal sheaves on `M`, with `K` arbitrary (not assumed invertible). The declarations are in the namespace `AlgebraicGeometry.Remark33`.

- `ideal_fg_of_isLocallyNoetherian`: every `K(U)` on an affine open is finitely generated.
- `ideal_colon_of_isLocallyNoetherian`: hence the sections of `I.hironakaColon K` on an affine open are the ring colon `(I(U) : K(U))` (by `ideal_colon_of_fg`).
- `comap_colon_of_isOpenImmersion_of_isAffine`: for an open immersion `c : Y ⟶ M` with `Y` affine, `(I : K).comap c = (I.comap c : K.comap c)`. Both sides are compared on global sections of `Y`: there the inverse image is the preimage along a ring isomorphism, and the colon commutes with preimage along a surjective ring map.
- `comap_colon_of_isOpenImmersion_of_isLocallyNoetherian`: the same for any open immersion `c`, by applying the affine case on each affine open of `Y` and comparing on that cover.

For a general morphism, `comap_colon_le` gives only an inclusion. The file cites [Wlo05, Proposition 2.4.2] and [Wlo05, Theorem 4.7.1].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/ColonComapOpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
