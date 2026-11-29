# Chartwise descent of the group operations of a scheme solution

Given an underlying scheme solution of a group-scheme Čech datum, work on an open
cover of a test scheme over the base. Pull the charts back to the covering scheme.
The unit section on each pulled-back chart belongs to the group of compatible
sections. Inverses and products of restrictions of compatible sections belong to
the same group because transport by the datum preserves the group operations.

Restriction to any pulled-back chart preserves the unit, inverse and product.
Consequently the chart sections for each operation agree on the pulled-back
overlap by `sectionRestriction_overlap`. The descended sections agree on the
overlap by `fpqcSectionDesc_overlap` and glue by `fpqcGlueRestriction`. Pulling
back the glued maps recovers the corresponding operations on sections.

For `fpqcOne`, `fpqcInv` and `fpqcMul` the covers are affine covers of the base,
the quotient and its relative square, respectively. The local section formulas
express how these maps act after pullback and precomposition by a test map.

This implements the descent of the group operations by morphism descent in Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, printed p. 156, using
§6.1 Theorem 6(a), printed pp. 135–136. The literature ID is
`bosch-lutkebohmert-raynaud-1990-neron-models` and the retained file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
