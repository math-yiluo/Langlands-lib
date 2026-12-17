# Fine compact labels cover the inducing summands

Fix theta-stable data. For any finite orthogonal decomposition of the
principal series at the imaginary projection, each constituent contains
a fine compact type. Indeed `exists_compactType_of_imaginarySeries`
produces an occurring type satisfying the grading estimate, and
`fine_of_grading` proves fineness. Applying `covered_principalFamily` to
`imaginarySeries_decomposition` thus produces a family of standard
inductions in which each inducing summand contains a fine compact label.
The choice `coveredFamily` retains this property in any output universe.

For any principal family, `inducingIndex` assigns a fine label to the
unique inducing summand where it occurs. `unique_inducing_piece` gives
multiplicity one in this summand and the occurrence criterion
`inducingIndex_iff`. The index is invariant under equivalence of labels
by transport of intertwiners. In particular, for `coveredFamily` any
complete finite list of labels maps surjectively to the inducing indices.
These conclusions concern compact occurrence in the inducing modules.
They use the internal grading, unitary induction and multiplicity results.
