# Lemma 102 at the mark `m = 0`

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.AssemblyZero`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.BD.eq_top_of_maxOrd_le_zero` shows that an ideal sheaf of maximum order at most zero is the unit ideal, since every point of its support has order at least one; so on `BDClass n 0 j` the ideal I is the unit ideal (`eq_top_of_bdClass_zero`). By `zeroFunctor_seq`, the value of `zeroFunctor n j` on such a triple is π₋₁, the blow-up of Z₋₁, with its empty blow-up deleted. At mark zero every point of a component of E lies in Z₋₁, as it specializes from a generic point and all of these are selected (`support_component_subset_support_Zminus1_zero`); saturating the component by Z₋₁ therefore gives the unit ideal, and `strictTransform_Zminus1_zero_eq_top` shows that its strict transform is the unit ideal, without a characteristic assumption.

Over characteristic-zero fields, `disjoint_cosupp_zeroFunctor` proves clause (1) by showing that the final strict transform of Eʲ is the unit ideal, so has empty support; if Z₋₁ is itself the unit ideal, the blow-up is deleted and Eʲ was already the unit ideal. `zeroFunctor_commutesWithSmooth` and `zeroFunctor_commutesWithBaseChange` use that Z₋₁ pulls back along smooth morphisms and changes of fields, and that deleting empty blow-ups commutes with flat surjective pull-backs (and is idempotent under flat pull-back, for the non-surjective case). `bdDataZero` and `exists_bdDataZero` bundle these as a `BDData n 0 j`.

Kollár's marks in [Kol07, Lemma 102] are at least one; the case m = 0 is this library's own extension.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/AssemblyZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
