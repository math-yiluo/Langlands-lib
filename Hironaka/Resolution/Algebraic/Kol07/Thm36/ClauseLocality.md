# Clauses (1)–(3) of Theorem 36 are local on the base

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.ClauseLocality`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a blow-up sequence T and a jointly surjective family of open immersions into its base, `smooth_composite_of_forall_pullback` proves smoothness of the last stage over a further base when it holds for each pulled-back sequence. Their last stages are open in and cover the original last stage, by the cartesian stage squares. `isIso_morphismRestrict_composite_of_forall_pullback` uses the same squares over a prescribed open V and locality of isomorphisms on the target. `smooth_composite_pullback_of_isOpenImmersion` and `isIso_morphismRestrict_pullback_of_isOpenImmersion` give the converses along a single open immersion.

If the original base is Noetherian, `exists_snc_support_composite_of_forall_pullback` shows that a subset pulled back to the final stage is the support of an SNC family when this holds on all open pieces. The theorem uses the open-cover characterization of existence of such a family; it does not require the local index sets or particular local ideals to agree. Its converse along a single open immersion, `exists_snc_support_pullback_of_isOpenImmersion`, pulls the family back along the stage lift and assumes that the end result is smooth over a field `k` of characteristic zero. `preimage_compl_smoothLocus_eq` says that the preimage of the singular locus of `f` under an open immersion `ι` is the singular locus of `ι ≫ f`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/ClauseLocality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
