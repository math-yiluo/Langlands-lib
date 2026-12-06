# The cosupport chain in the proof of the going-up theorem

Module `Hironaka.Resolution.Algebraic.Balanced.GoingUpChain`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In `Hironaka.Sequence`, `cosupp_markedTransformSeq_subset_of_le` is the reverse inclusion of cosupports for an inclusion of ideals at the same mark and stage, by monotonicity of marked transforms and antitonicity of order. For a closed immersion g, `mem_genericPoints_support_map_iff` identifies generic points of a pushed-forward centre with the images of those of the original centre: the closed embedding identifies its support with the closed image and reflects specialization. Thus `ordAlongEq_map_of_cosupp_subset` gives exact order m along the pushed-forward centre when the ambient ideal has maximum order at most m, the original centre has order at least m for the restricted input ideal, and g carries the latter cosupport into the ambient cosupport.

On a scheme smooth of specified relative dimension over a characteristic-zero field, `cosupp_pow` gives the same cosupport for (A,c) and (Aˢ,cs), for s ≥ 1. `cosupp_markedTransformSeq_pow` transports this through a smooth sequence of order at least c. For D-balanced I and a smooth divisor S, `cosupp_markedTransformSeq_subset_iInter` puts the stagewise cosupport of (I restricted to S, m) inside each cosupport of the transformed restriction of DʲI marked by m − j, for j < m. The required sequence on S has order at least m for the restriction of I. The proof compares powers at the common mark m(m − j), using D-balancedness, equality in the power rule for the original marked ideal, and only the power inclusion in the derivative direction. See [Kol07, 90] and [Kol07, Definition 59].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Balanced/GoingUpChain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
