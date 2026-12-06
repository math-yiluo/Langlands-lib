# The hypotheses of Theorem 105: classes of morphisms, global and local triples

Module `Hironaka.Resolution.Algebraic.Kol07.Globalization`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a colimit cofan of schemes, `isIso_sigmaDesc_of_isColimit_cofan` identifies its vertex with the coproduct. Its injections are open immersions with disjoint images covering the vertex; `nonempty_isColimit_cofanMk_of_range` proves the converse. The disjointness is in the coproduct, not in a later common target.

`isGlobalizationClass_smooth`, `isGlobalizationClass_etale`, and `isGlobalizationClass_openImmersionCoprods` verify the smoothness, base-change and coproduct clauses of Kollár’s Theorem 105 (`IsGlobalizationClass`) for all smooth morphisms, all étale morphisms, and `openImmersionCoprods`: the morphisms f : Y → X whose source is the vertex of a colimit cofan ιᵢ : Uᵢ → Y with every ιᵢ ≫ f an open immersion. Such an f is étale (`openImmersionCoprods_etale`), and every open immersion is one with a single summand. For the third class, pulling back the disjoint open summands gives a new cofan, and composing coproduct descents reindexes the summands by a dependent sum. Ordinary open immersions alone fail the coproduct clause: `not_isOpenImmersion_sigmaDesc_id` uses the fold map on two copies of a nonempty scheme, so `not_isGlobalizationClass_isOpenImmersion`. `IsGlobalizationClass.respectsIso` records that every such class respects isomorphisms.

`Triple.GlobalizationData.of_le` enlarges the morphism class, whereas `GlobalizationData.restrict` narrows the global triple domain. In both `OrderSeqAssignment` and `OrderGeSeqAssignment`, `commutesWithSurjectionsIn_smooth_iff` identifies the smooth case and `CommutesWithSurjectionsIn.mono` restricts compatibility to a smaller morphism class; `CommutesWithSmoothSurjections.commutesWithSurjectionsIn` gives commutation with the surjections in any `IsGlobalizationClass`, since its members are smooth.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Globalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
