# A common complement for two regular systems of parameters

Module `Hironaka.Algebra.Local.RegularSystemCommon`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In a regular local ring, let a generating family zᵢ (0 ≤ i ≤ d) of 𝔪 have classes giving the specified residue-field basis of 𝔪/𝔪². Fix an index p₀ and a set T of protected indices not containing p₀. If x′ ∈ 𝔪 has cotangent class outside the span of the classes indexed by T, then `exists_cons_regularSystem_common` supplies d elements y containing every zᵢ with i ∈ T, such that both (zₚ₀, y) and (x′, y) generate 𝔪.

The construction `tiltedComplement` adds a multiple of zₚ₀ to each of the coordinates other than p₀. Such a change always preserves generation together with zₚ₀. If the coefficient of z̄ₚ₀ in x̄′ is nonzero, no change is needed. Otherwise some coefficient at an unprotected index is nonzero; at that index add zₚ₀. In either case the cotangent classes of (x′, y) span the full space, giving generation by Nakayama.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/RegularSystemCommon.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
