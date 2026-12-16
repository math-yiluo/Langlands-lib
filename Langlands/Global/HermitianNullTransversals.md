# Additive domains in the null-vector chart

`IsFiniteAddTransversal` requires a measurable set of positive finite mass
meeting each additive orbit in exactly one representative. The uniqueness
condition holds everywhere so that one can reduce successive coordinates in
`IsTriangularGroupChart.fundamentalDomain`.

For a discrete subgroup of a second-countable Hausdorff topological additive
group with Borel additive Haar measure, a compact set meeting every orbit
suffices. In multiplicative notation `LeftCosetSpace.fundamentalDomain` gives
an exact Borel transversal. Its mass is nonzero because countably many
translates cover the group. The compact cover gives a dyadic cover at index
zero, so `HasDyadicCover.finite_mass` gives the finite upper bound.

`exists_frameShiftTransversal` and `exists_frameSkewTransversal` apply this
argument to the additive diagonals of `HermitianNullDiagonal`. The shift
diagonal injects continuously into the discrete triple lattice by adjoining
two zeros. The skew diagonal injects continuously into the shift diagonal by
forgetting the skew constraint. For the first compact cover the proof uses
`hasCompactAdditiveReduction`. For the second it applies
`compact_radical_middle` with zero coefficient and zero shifts. The equations
for the middle entries then hold by skew symmetry, and the reducing
translation is rational and skew. Restricting the compact boxes to the closed
skew subspaces preserves compactness. Neither domain requires a choice of
nonzero Hermitian coefficient.
