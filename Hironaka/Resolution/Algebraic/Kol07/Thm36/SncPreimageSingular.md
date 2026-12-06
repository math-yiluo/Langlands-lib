# The preimage of the singular locus is a simple normal crossing divisor

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.SncPreimageSingular`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`exists_isSnc_comap_totalTransformSeq_last_of_forall` considers a smooth ambient blow-up sequence T over a characteristic-zero field, an initially empty boundary, and a closed immersion of a locally finite-type k-scheme X with kernel I. At the last stage, assume the strict transform of X is open in a subscheme meeting the transformed boundary with normal crossings. Through every point of the strict transform require an integral closed subscheme of X whose strict transform passes through the point and is not contained in any center at its stage. Also assume the last restricted scheme is smooth over k and no restricted center lies over a smooth point of X.

Then the inverse image of the final ambient boundary on the last restricted scheme is a simple-normal-crossings family with support exactly the preimage of the complement of the smooth locus. The generic point of the integral subscheme avoids all the exceptional supports, so no member of the transformed boundary contains the strict transform of X near the given point (no inclusion of stalk ideals there). Off the exceptional supports, the ambient stalk map is an isomorphism and the transformed ideal identifies with the original ideal, so the smoothness of the resolved stalk implies smoothness at the image. The integral-X specialization uses X itself; the `…_take_of_forall` and `…_take` variants transport the criterion to a truncation.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/SncPreimageSingular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
