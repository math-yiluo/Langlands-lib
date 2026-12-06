# Step 1 of marked order reduction: reducing the order of the nonmonomial part below the mark

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Step1NonmonomialPart`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a marked triple over a characteristic-zero field, `nonmonomialTriple` replaces I by its nonmonomial factor N(I), leaving the ambient and boundary intact. `roundOrder` is the finite maximum order d of N(I). In `BMOClass n m`, when d ≥ m, `step1Round` uses the supplied order reduction `BOData n d` on that triple. Since I is contained in N(I), the round is also a sequence of order at least the original mark m for I.

`nonmonomialPart_markedTransformSeq_last_eq` compares the final nonmonomial parts of a marked transform of I and a weak transform of an everywhere nonzero ideal J with the same initial nonmonomial part. It requires that the same sequence be of order at least m for I and of exact order d for J. The proof iterates the one-step rule for nonmonomial factors, using agreement between marked and weak transforms in exact order. With J = N(I), the idempotence of taking the nonmonomial part and the BO order drop give `roundOrder_roundTriple_lt`.

`step1` recurses on d, using a round while d ≥ m and the empty sequence otherwise. It gives an order-≥m sequence without empty centers, and `roundOrder_induced_step1_lt` proves that the last marked triple has nonmonomial order below m. It does not yet bound the order of the full ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Step1NonmonomialPart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
