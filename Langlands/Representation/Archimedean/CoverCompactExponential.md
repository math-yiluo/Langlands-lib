# Exponential coordinates on the covered maximal compact subgroup

For a finite central cover \(p\), `coverCompactExp` maps the model space
`R.compactLieAlgebra` into the preimage \(\widetilde K\) of the maximal
compact subgroup. It converts a direction by `compactLieAlgebraLinearEquiv`
and evaluates the lifted compact one-parameter subgroup at time \(1\).
The scalar-line identity `coverCompactExp_smul` gives the exponential at
arbitrary times and yields the addition law along each line.

The map projects to the exponential on the closed linear realization of
the maximal compact subgroup. It is continuous by restriction of the
ambient lifted exponential, and `contMDiff_coverCompactExp` transports
smoothness of the linear exponential through the chart-lifting criterion.

Near zero, the map \(Y\mapsto k\,\mathrm{coverCompactExp}(Y)\) takes values
in the source of the lifted chart at \(k\). Its projection follows the
translated exponential in the base, so the lifted chart sends it to \(Y\).
The local inverse identity gives `eventuallyEq_extChartAt_symm_coverCompactExp`.
Consequently, `contMDiffAt_iff_coverCompactExp` tests smoothness of a
real-normed-space-valued function at \(k\) by ordinary smoothness in the
translated exponential coordinates at zero.
