# Monotonicity of the order along specialization

Module `Hironaka.Scheme.IdealSheaf.Order.Specialization`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a quasi-sober T₀ space, every point of a closed set is a specialization of one of its generic points (`Closeds.exists_mem_genericPoints_specializes`). Zorn's lemma gives a maximal irreducible subset containing the given point; its closure is irreducible, hence closed by maximality and represented by a generic point.

For an upper semicontinuous order function, `ord_le_ord_of_specializes_of_upperSemicontinuous` shows that order can only increase under specialization, since the superlevel sets are closed. Thus `ordAlong_eq_iInf_of_upperSemicontinuous` computes order along an irreducible closed set by the infimum over that set. In a Jacobson space, `ordAlong_eq_iInf_closedPoints_of_upperSemicontinuous` takes the infimum over the closed points of the set only: when the order along it is a finite m, the locally closed set of its points of order below m+1 contains the generic point, hence a closed point. For a possibly reducible closed set, `leOrdAlong_iff_forall_mem_of_upperSemicontinuous` extends the generic-point lower bound to every point. The versions without the hypothesis (`ord_le_ord_of_specializes`, `ordAlong_eq_iInf`, `ordAlong_eq_iInf_closedPoints`, `leOrdAlong_iff_forall_mem`) hold on a scheme smooth of fixed relative dimension over a characteristic-zero field, where the order is upper semicontinuous and the space is Jacobson.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Specialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
