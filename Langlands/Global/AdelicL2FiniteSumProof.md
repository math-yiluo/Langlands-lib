# Projection and summation on adelic finite vectors

`adelicL2FiniteSum` proves `AdelicL2FiniteSumStatement`. Right translation
on the canonically measured \(L^2([G])\) is a linear isometry. The
closedness of each summand gives its orthogonal projection, and
invariance under translation by \(g\) and \(g^{-1}\) lets
`TraceFormula.IsotypicTrace.starProjection_commute` commute that
projection with right translation. On the archimedean compact subgroup,
`FiniteVectors.IsFiniteVector.map` then preserves the finite-dimensional
orbit span. On the finite adelic factor, the same open subgroup fixes the
projected vector.

The forward linear map has the orthogonal projections as its
coordinates. Both the sum of the summands and the finite-vector
submodule contain the sum of any tuple of these coordinates, so finite
summation gives a map in the opposite direction. Mathlib's
`OrthogonalFamily.sum_projection_of_mem_iSup` reconstructs a vector from
its coordinates. Projecting a sum keeps the coordinate in the chosen
summand and kills every other coordinate by orthogonality. These two
identities give the linear equivalence and its stated formulas.

This implements the finite-sum step used in Getz–Hahn, *An Introduction
to Automorphic Representations* (`getz-hahn-2024-automorphic-representations`,
SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
Theorem 9.7.3 at (9.40), printed pp. 265–266 (PDF pp. 277–278). The
archimedean compact finiteness and finite adelic level follow the two
conditions at (6.24), printed pp. 170–171 (PDF pp. 184–185).
