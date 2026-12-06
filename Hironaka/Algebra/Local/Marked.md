# Marked ideals and their cosupport

Module `Hironaka.Algebra.Local.Marked`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

A marked ideal `IsLocalRing.MarkedIdeal` is a pair (I, m) consisting of an ideal of a commutative ring and a natural number. A marked element `IsLocalRing.MarkedElem` is a pair (f, m), with associated principal marked ideal `MarkedElem.toMarkedIdeal`. Multiplication multiplies the ideals or elements and adds the marks. Addition is defined for equal marks; on ideals it takes their sum and keeps the common mark.

At the closed point of a local ring, `MarkedIdeal.InCosupp` means m ≤ ord I, equivalently I ⊆ 𝔪ᵐ (`inCosupp_iff_le_pow`). The predicate for (f, m) is equivalent to f ∈ 𝔪ᵐ and agrees with the principal-ideal predicate. The order inequalities give `inCosupp_anti`, `inCosupp_mul` and `inCosupp_pow`; for equal marks, `inCosupp_add_iff` follows because the order of the sum is the smaller order. For a regular local ring, `inCosupp_pow_iff_of_ordElem_mul` gives an equivalence for (I^c, m·c) when c ≥ 1, assuming additivity of element order on products; the reverse implication cancels the positive factor c.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Marked.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
