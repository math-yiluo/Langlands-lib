# Lipschitz control by skew derivatives of a real standard profile

`realStandardProfileLipschitz` proves `RealStandardProfileLipschitzStatement`.
For each rank there is a finite set of real skew matrices such that the compact
profile of every compact-finite real standard vector has a matrix-norm
Lipschitz constant bounded by a rank-dependent constant times the sum of the
profile supremum norm and the supremum norms of its derivatives along those
matrices. The same directions and constant work for every list of real blocks.

`hasDerivAt_compactFiniteProfile_expCurve` uses compact compatibility of the
actual Harish-Chandra module with the orthogonal exponential curve and
pointwise compact evaluation. Express a skew direction in a finite real basis
of the skew subspace. The bounded coordinate maps and linearity of the genuine
real Lie action bound the derivative in that direction by its matrix norm
times the sum of the basis derivative norms. Apply the uniform local-logarithm
Lipschitz estimate to the compact profile.
