# Compact charts for refinement

Refinement applies a fixed coefficient map to the restricted section at each
element of the maximal compact subgroup. The formula
`compactRestriction_refinementSourceEquiv` follows from
`refinementSourceEquiv_eval`.

The inverse chart map is obtained at a single parameter by splitting the
injective refined compact restriction as a linear map of complex vector
spaces and applying the inverse induced equivalence there. The extension
`extendParameter` preserves compact restriction. Together with the fixed
forward chart map, this proves that the inverse chart map computes the inverse
induced equivalence at every parameter.

These are compact-picture consequences of the induction-in-stages
identification used in §I.10, p. 639, in Mœglin–Waldspurger.

[Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989)](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)
