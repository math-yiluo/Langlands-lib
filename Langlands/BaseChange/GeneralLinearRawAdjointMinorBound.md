# Projected adjoint minors in raw conjugator coordinates

Let `F` be a nonarchimedean local field, `S` a compact subset of a rational
maximal torus of `GL_n(F)`, and `K` a compact set of conjugators. For
`t ∈ S` and `k ∈ K`, put `a = k⁻¹ t k`. The matrix of the linear map
`X ↦ (Ad(a) − 1)(k⁻¹ X)` uses matrix units on the source and target.
The minor `adjointDefectRawLowerMinor` retains the strictly lower target
entries and selects the same number of distinct source entries.
`generalLinearRawAdjointMinorBound` proves that the square root of the
absolute Weyl discriminant of `t` is bounded by a positive constant times
the absolute determinant of some such minor. One constant serves all
pairs in `S × K`. Absolute values are residue-normalized.

The matrix for left multiplication by `k` undoes the change from raw
entries to left-translated tangent coordinates. Its finitely many minors
are continuous in `k`, so their absolute values have a common bound on
`K`. Multiply the strictly lower row projection by the appropriate
columns of this matrix to recover a minor of `Ad(a) − 1`.
Cauchy–Binet and the ultrametric triangle inequality bound its absolute
determinant by the common bound times the largest raw minor. The
compact-torus projected adjoint estimate then gives the stated
discriminant bound.

The change of tangent coordinates is for the triangular multiplication
and conjugation map in Harish-Chandra, *A submersion principle and its
applications* (1981), §3, printed p. 97. The averaging argument uses the
map in §4, printed pp. 98–99, and in Theorem 4 of §5, printed pp. 101–102.
The group discriminant uses the convention in Clozel, *Invariant harmonic
analysis on the Schwartz space of a reductive p-adic group* (1991),
printed p. 105.
