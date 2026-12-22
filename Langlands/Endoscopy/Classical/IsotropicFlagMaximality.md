# Maximality for ordinary isotropic flags

For the split symplectic and odd special orthogonal groups and for both
parities of quasi-split unitary groups, the standard isotropic flags are
indexed by finite sets of positive dimensions at most the Witt index `n`.
The module derives the maximality test in these matrix models for AGIKMS
§§1.1–1.2 and Appendix C.1. The even special orthogonal case has a separate
flag description because of the two possible isotropic completions.

`Cuts.equivIndices` changes from dimensions to subsets of `Fin n` by
subtracting one. The bounds on each cut give the inverse calculation,
which also shows that inclusion and singleton sets are preserved.
In both `SplitBC` and `QuasiSplitUnitary`, `standardParabolic_le_iff` then
identifies inclusion of standard stabilizers with reverse inclusion of the
selected dimensions. This uses the matrix identification `stabilizer_eq`
and the separating points in `StandardFlags.stabilizer_le_iff`.

`standardParabolic_maximal_iff` and `conjugate_standardParabolic_maximal_iff`
apply the corresponding general tests from `FlagMaximality`. A given
stabilizer, or any of its conjugates, is maximal among the proper rational
parabolics exactly when its flag has one cut. In rank zero the index type
is empty. `SplitBC.rank_zero` uses this fact to show every rational
parabolic is the whole group. The unitary counterpart is
`QuasiSplitUnitary.rank_zero` in `UnitaryRationalComparison`.
