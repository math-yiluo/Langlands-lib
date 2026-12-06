# Affine space over `k`: polynomial maps, coordinate inclusions and shears

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineSpace`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`polynomialMap` defines a morphism of affine spaces from a tuple of polynomials by evaluation on coordinate rings. `coordInclFst` and `coordInclSnd` set the complementary coordinate block to zero; evaluation onto the retained coordinate ring is surjective, so the two inclusions are closed immersions. `shearY` fixes x and adds v(x) to y, while `shearX` fixes y and adds w(y) to x. Both are over k. `prodEmb` combines the coordinates of two maps from a scheme into affine spaces; it is defined as a map to combined affine space, not by forming a scheme fiber product.

`affineSpaceTriple k n I hI` is the triple (𝔸ⁿ_k, I, ∅) for a given ideal sheaf I on 𝔸ⁿ_k with nonzero stalk at every point (`hI`). The structure morphism has smooth relative dimension n, and the empty boundary is SNC. The coordinate constructions and this triple are defined over any field.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/AffineSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
