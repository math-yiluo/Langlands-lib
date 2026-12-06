# Every affine scheme of finite type has an admissible embedding

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.AdmissiblePairs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an affine scheme locally of finite type over k, `exists_admissibleEmbedding` supplies a closed immersion over k into a smooth affine ambient triple with empty boundary and ideal equal to the embedding kernel. A finite set of generators of the affine coordinate ring gives a closed immersion into affine space. Following it by the inclusion of 𝔸^N as a coordinate hyperplane of 𝔸^{N+1} gives a kernel that is nonzero at every ambient stalk (`isNonzeroEverywhere_ker_comp_coordInclFst`), since it contains the extra coordinate and localization of the ambient polynomial domain is injective.

`exists_admissibleEmbedding_of_codim` gives an admissible pair whose ambient local ring has Krull dimension at least two at the image of every generic point of X. It starts from the embedding of `exists_affineEmbedding` into 𝔸^N, which has this property, and follows it by the hyperplane inclusion 𝔸^N ↪ 𝔸^{N+1}; that closed immersion has surjective stalk maps, so the dimension at the image does not drop. Neither construction requires the input scheme to be integral.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/AdmissiblePairs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
