# A generic point of codimension at least two is absorbed by some centre

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Absorption`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a locally Noetherian ambient scheme, `exists_mem_center_support_of_isInvertible_comap_composite` considers a generic point η of an irreducible component of V(I) whose local ring 𝒪_{A,η} has dimension at least two. If pullback to the end of a blow-up sequence makes I invertible, a center has a point over η. Otherwise every stage has a unique point over η and its stalk is unchanged, so invertibility at the last stage makes I principal at η. The maximal ideal of this stalk is minimal over I, contradicting the principal ideal theorem.

If the subscheme V(I) is integral and η is its generic point, `exists_centerContains_of_exists_mem_center_support` upgrades the first such hit to scheme-theoretic containment of its strict transform in the center: the unique point over η is generic in the strict transform, and the latter is reduced. `exists_centerContains_of_isInvertible_comap_composite` combines these arguments. `exists_centerContains_BP_of_isInvertible` specializes to an integral closed immersion with ideal equal to that of a characteristic-zero ambient triple and the same codimension condition at its generic point; invertibility on `BP` is still an explicit hypothesis here.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Absorption.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
