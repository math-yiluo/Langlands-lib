# The dictionary, part II: total transforms and boundaries, and simple normal crossings as only normal crossings

Module `Hironaka.Resolution.Algebraic.Snc.DictionaryBoundary`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`support_totalTransform_eq` identifies the support of the total transform of a divisor family on a locally Noetherian scheme with the union of the inverse images of its support and of the center support. Over the center the exceptional divisor accounts for the points; away from it the strict transforms account for the inverse images of the old members. Taking reduced ideals gives `unionIdeal_totalTransform`, equating the reduced union of the ordered total transform with the reduced boundary transform. Iterating gives `boundarySeq_eq_unionIdeal_totalTransformSeq`: along a blow-up sequence, Hironaka's boundaries started at the reduced union of a family are the reduced unions of Kollár's total transforms. For a reduced `E` on a Noetherian scheme the same holds with the component family of `E` (`boundarySeq_eq_unionIdeal_totalTransformSeq_componentFamily`).

On a scheme smooth over a field, `HasSncWith.isSncBoundaryWith_unionIdeal` turns Kollár's simple normal crossings of an arbitrary family with `Z` into Hironaka's only normal crossings of its reduced union with `Z`; with `Z = ⊥` this gives `IsSnc.isSncBoundary_unionIdeal`. At each stalk the union ideal is the radical of the product; its minimal primes are among the principal primes of the regular parameters corresponding to members through the point. The same parameters describe the center. `HasSncWith.isSncBoundaryWith_boundarySeq` and `IsOrderSeq.isSncBoundaryWith_boundarySeq` apply this at every stage of a smooth blow-up sequence, on a Noetherian `X` smooth over `k` of characteristic zero, with `E` reduced and the sequence starting from its component family: each boundary `E_i` has only normal crossings with the center `Z_i`. The converse direction is not proved here.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Snc/DictionaryBoundary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
