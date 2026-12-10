# Holomorphy of the opposite-chart mass

The localized section in the opposite chart has a fixed determinant power
and a parameter-dependent factor \(e^{-(\nu+\rho)(X(Y))}\), where \(X(Y)\)
is the split logarithm of the lifted opposite exponential. The map
`complexDualEvaluation` sends a split vector to evaluation at that vector.
It is continuous and real-linear in the split vector, and each evaluation
is complex-linear in the parameter.

For a finite central cover, a minimal parabolic pair, and a finite measure
\(\kappa\) on the lifted maximal compact, `coverOppositeVectorMass`
integrates the localized seed against the opposite-chart modular measure
and divides by the mass of the determinant power for that measure.
For each compact parameter set \(Q\),
`exists_differentiableOn_coverOppositeVectorMass` gives a single threshold.
Every determinant power at or above it gives a holomorphic vector mass on
\(\operatorname{int} Q\) for every continuous seed on the lifted compact.
Near each parameter in \(\operatorname{int} Q\), a polynomial in the chart
norm times a fixed integrable power of the determinant weight dominates the
integrand and its complex Fréchet derivative. The derivative estimate uses
the split logarithm bound and the operator norm of `complexDualEvaluation`.
Differentiation under the Bochner integral proves the result.

For a fixed seed, determinant power, and split time,
`differentiableOn_coverSplitAverageNormalization` gives holomorphy on an open
parameter set where the vector mass is complex differentiable and the
compact Schur scalar is nonzero throughout. This scalar is the Hermitian
pairing of the seed value at the identity with the vector mass, divided by
the complex dimension of the coefficient space (`Module.finrank ℂ V`).
The normalization is the product of the reciprocals of the Schur scalar,
the determinant-power mass, and the split matrix coefficient scale. The
cutoff theorem supplies the differentiability hypothesis on \(\operatorname{int} Q\).

This is a finite-cover form of the parameter dependence of the localized
coefficients in Bernstein–Krötz, *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, §§12.1.4–12.1.5. The localized opposite-cell seed
and split rescaling in §12.1.4 lead to the reciprocal coefficients in the
proof of Theorem 12.8. The argument here uses the determinant cutoff and
dominated differentiation for the normalization used with a vector seed.
