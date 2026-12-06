# The boundary-clearing functor `BD_{n,m,j}`: its class, its data and the first center

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Data`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`AlgebraicGeometry.Scheme.DivisorFamily.nth E j` is the j-th member of a divisor family in the linear order of its index set, positions counted from 0. `AlgebraicGeometry.Triple.HasDimLE` means that the structure morphism is smooth of some fixed relative dimension at most n. `Triple.BDClass` adds maximum order at most m and the existence of a boundary member at position j, that is, j is less than the number of members. Kollár's dim X = n is read as dim X ≤ n.

`Hironaka.BDData` states clauses (1)–(2) of [Kol07, Lemma 102] as fields: over each characteristic-zero field, an assignment of order-m sequences without empty centres, final marked cosupport disjoint from the support of the strict transform of the selected boundary member, and commutation with smooth morphisms and changes of field. It does not assert existence or include clause (3).

`Hironaka.BD.Zminus1` is the vanishing ideal of the supremum of closures of generic points of the boundary support where the order is at least m. The supremum is taken among closed sets, and the vanishing ideal equips it with the reduced structure. `piMinusOne` is the singleton sequence blowing up that ideal, without deleting the step when the centre is empty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Data.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
