# Theorem 92: uniqueness of maximal contact up to étale equivalence

Module `Hironaka.Resolution.Algebraic.MaximalContact.Theorem92`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, suppose X is smooth of fixed relative dimension, I is MC-invariant at a positive mark m, and H and H′ satisfy static maximal contact. Each separately forms a simple-normal-crossings family when appended to E. `etaleEquiv_of_isMCInvariant` gives a common étale comparison whose two images contain the order-≥m locus, not necessarily all of X. It does not require m to be the maximum order of I.

`exists_etaleNbhdPair_conditions` constructs the comparison near each closed point in that locus. Common boundary parameters and two contact parameters give two étale coordinate maps; their graph pair induces the required automorphism on completed local rings. The completed equalities and agreement modulo the contact ideal descend to an open of the pair. Taking the coproduct of those opens gives the stated étale equivalence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Theorem92.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
