# The quotient of the mixed middle induction

`mixedMiddleStructure` proves `MixedMiddleStructureStatement` from
`MixedPairInputs`, the middle extension step in the proof of AGIKMS
Proposition 4.5.2.

Apply `mixedMiddleStructureReduction` to `arthurRow`. The latter supplies
Arthur's normalized row for the swapped distinguished block, since swapping
preserves the given parity and the singleton has positive total degree.
The reduction descends the given larger nonsplit extension along normalized
induction with first factor `hat`. It identifies the irreducible quotient
of the two half twists of `base` by cancelling the multisegment of `hat`.
The resulting nonsplit extension has left term `low`, inclusion \(j_0\)
pointwise, and right term the representation of the chosen row.
