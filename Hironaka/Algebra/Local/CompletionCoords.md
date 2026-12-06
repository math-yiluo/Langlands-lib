# The completion `R̂` and its relation to `R`

Module `Hironaka.Algebra.Local.CompletionCoords`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a Noetherian local ring R, its maximal-ideal-adic completion R̂ is local and adically complete with the same residue field, and its maximal ideal is the extension of that of R. `IsLocalRing.algebraMap_mem_maximalIdeal_pow_iff` identifies membership in each maximal-ideal power before and after completion. Testing all finite powers gives invariance of element order and ideal order (`IsLocalRing.ordElem_algebraMap_adicCompletion`, `IsLocalRing.ord_map_adicCompletion`). R → R̂ is faithfully flat, so IR̂ ∩ R = I and extension of ideals is injective (`IsLocalRing.comap_map_adicCompletion`, `IsLocalRing.map_adicCompletion_injective`), and IR̂ is the image of the completion of the module I (`IsLocalRing.range_adicCompletion_map_subtype`).

The completion D̂ of a derivation D of a local ring restricts to D along R → R̂; if R is a ℚ-algebra and a ℚ-derivation D kills the image of a ring k, so does D̂ (`IsLocalRing.adicCompletion_algebraMap_eq_zero`). For regular coordinates c on a regular local ℚ-algebra, the completed coordinate derivations take the Kronecker-delta values on the completed parameters. They commute because both compositions can be computed on a representative two quotient levels higher. When R̂ is assumed regular local, `IsLocalRing.RegularCoords.adicCompletion` packages these operators and parameter images into regular coordinates; the count uses preservation of the maximal ideal's minimal number of generators. Regularity of R̂ is an input to this construction, not proved here.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CompletionCoords.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
