# Existence and convergence of nilpotent orbital distributions in types B and C

`Langlands.Endoscopy.SplitBC.splitNilConvergence` proves `SplitNilConvergenceStatement`.

For a nilpotent matrix $x$ skew with respect to the defining form, `Generic.skewGrading` produces a skew grading element $h$. Its integer weight spaces span, are independent and pair only in opposite degrees. The operator $x$ raises weights by two, so it belongs to the second filtration step on the Lie algebra. The same grading theorem supplies commutator lifts in positive degrees.

The split coordinates give a nondegenerate form, as seen by pairing with reversed coordinate vectors. The middle block is anisotropic by `exists_ne_rev` and the bound on the dimension. The compact integral model satisfies line reduction, so `gradedCompact` gives compactness of the quotient by the weight filtration stabilizer. Equality with the canonical module topology transports this compactness to the chosen topological data.

The skew subspace is closed under commutators by the transpose rule. The separation property of the trace pairing follows from the triangular realization `splitTrace`. Apply `filteredDensity` to obtain commutator lifts from step zero onto step two and a continuous density there.

The point stabilizer is closed because it is the centralizer of the matrix. Choose a Haar measure on it. `Generic.splitStabilizerUnimodular` makes this measure right invariant, so `compatibleMeasureExists` supplies a quotient measure for it and the given group measure. Apply `filteredConvergence` with the chart from `splitExponential`. This gives integrability on every test and a distribution, and the chosen measures witness `Generic.QuotientOrbital`.
