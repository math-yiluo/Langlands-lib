# Finite sampling of the Borel Gram diagonal

`borelFiniteApprox` proves the finite-radius approximation property for the diagonal Gram entries of arbitrary smooth adelic test pairs under the stated Levi eigenbasis, spectral expansion and exact pairing hypotheses.

Take the larger of the threshold for `kpLineGramFinite` and the uniform threshold for `ExactPairings` in the chosen centre chart. Given finitely many larger radii, remove the null set for interpolation and the singleton zero. For each remaining parameter and inducing index, the interpolating pair has standard expansions. Their convolutions on the imaginary axis give exactly the requested diagonal at the selected radii.

The auxiliary `ExactDiagonal.coefficients` writes the exact Maass–Selberg diagonal as an affine function of the radius plus the difference of two exponentials with opposite frequencies. The coefficient of each exponential includes the factor $\pi/(2\pi i t)$. A nonzero such coefficient forces a nonzero crossed Weyl entry. By `borelWeyl_support` the vector then has determinant type, so `borelTwistSpeed` gives the required normalized discriminant identity. The same coefficients work at all selected radii with zero error.
