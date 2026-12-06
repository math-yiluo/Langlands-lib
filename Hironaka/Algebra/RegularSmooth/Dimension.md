# The dimension of a smooth local ring

Module `Hironaka.Algebra.RegularSmooth.Dimension`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let S be standard smooth of relative dimension n over a perfect field k, and let 𝔮 be a prime with residue field κ. The theorem `ringKrullDim_localization_add_finrank_kaehlerDifferential_residueField` gives
dim S_𝔮 + dim_κ Ω_{κ/k} = n.
The localization is regular, so its Krull dimension is the dimension of its cotangent space. The residue field is formally smooth over k, making the residue conormal sequence short exact. The middle dimension is n, by localization of differentials and the rank formula for standard smooth algebras.

The residue field is essentially of finite type over k. Over a perfect field its differential dimension equals its transcendence degree, so `ringKrullDim_localization_add_trdeg_residueField` gives dim S_𝔮 + trdeg_k κ = n. If 𝔮 is maximal, the residue field is finite separable over k, its differentials vanish, and `ringKrullDim_localization_of_isMaximal` gives dimension n.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/Dimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
