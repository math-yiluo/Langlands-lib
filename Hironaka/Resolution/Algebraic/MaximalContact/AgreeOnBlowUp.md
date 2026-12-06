# The inductive step of Theorem 97: the defects, and the pieces of the one-step descent

Module `Hironaka.Resolution.Algebraic.MaximalContact.AgreeOnBlowUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`defect ψ ψ′ V a` is the difference ψ*a − ψ′*a of the pullbacks of a section a on V, restricted to the intersection of the two inverse images of V. For morphisms ψ, ψ′ that agree on the closed subscheme V(M), `germ_defect_mem` puts its germ in the stalk of M at each point of V(M) in the common domain. For flat ψ, ψ′ that agree on V(M), `eq_of_comap_eq_of_agreeOn_of_le` identifies two centers Z, Z′ with ψ*Z = ψ′*Z′ when the support of Z lies in the image of ψ, that of Z′ in the image of ψ′, and M ≤ ψ*Z: the agreement then holds on the pulled-back center and flat descent applies.

`comap_blowUpπ_le_markedTransform_one` gives π*M ≤ π⁻¹_*(M, 1), and `AgreeOn.comp_left` pulls agreement back along any morphism. From these, `agreeOn_blowUpMap_comp_π` shows: if f, g agree on V(M) and f*C = g*C, the two blow-up lifts composed with the projection of the target blow-up agree on V(π⁻¹_*(M, 1)). This is not agreement of the lifts themselves. For M ≤ J, `exceptionalDivisor_mul_markedTransform_one` is 𝒪(F)·π⁻¹_*(M, 1) = π*M on the blow-up of J. `isUnit_one_sub_of_mem_stalkIdeal` makes 1 − d a unit for d in the stalk of M at a point of V(M), and `ratio_identity` cancels a nonzerodivisor in the relation between chart ratios. `agreeOn_iff_forall_gen` tests agreement on V(M) for morphisms from an affine scheme to Spec B by the membership in M of the defects of ring generators of B; the global ideal of the closed subscheme is the kernel of restriction.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/AgreeOnBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
