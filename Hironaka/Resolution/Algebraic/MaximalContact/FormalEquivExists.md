# Theorem 92, the formal half: formal equivalence at a closed point of the cosupport

Module `Hironaka.Resolution.Algebraic.MaximalContact.FormalEquivExists`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, on X smooth of fixed relative dimension, `formallyEquivalentAt_of_isMCInvariant` gives formal equivalence at a closed point of order at least m, for m ≥ 1 and an MC-invariant ideal I. H and H′ are of maximal contact in the static form (`IsMaximalContact`), and each can be appended separately to E with simple normal crossings.

In the stalk choose generators x₁, x₁′ ∈ MC(I) of H and H′ and a shared tuple y containing the equations of the boundary members through p, with (x₁, y) and (x₁′, y) regular systems of parameters. In the coefficient-field chart for `(x₁′, y)`, `exists_formalAutomorphism` changes the first variable by the image of x₁ − x₁′ and fixes the others; the resulting tuple is a regular parameter system. The change is a substitution of the form `IsOnePlus` for the completed maximal-contact ideal. `isInvariantOnePlus_comap_completionIdeal` and `map_comap_completionIdeal_eq_of_isOnePlus` supply preservation of the completed I from MC-invariance, for any such chart, by identifying it with a Cohen chart. The substitution is the identity modulo the completed contact ideal, and its action on the principal generators gives the comparison of H and H′ and fixes each completed boundary member.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/FormalEquivExists.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
