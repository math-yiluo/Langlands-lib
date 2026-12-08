# Right differences of compact complex standard profiles

For each rank, a finite family \(\Gamma\) of skew-Hermitian directions
controls right differences of every compact-finite complex standard
profile. The bound is
\[
\|\phi(xk)-\phi(x)\|
\le C\bigl(\|\phi\|_\infty+\sum_{X\in\Gamma}\|R(X)\phi\|_\infty\bigr)
\|k-1\|,
\]
with the matrix row-sum norm. The directions and the constant depend
only on the rank.

The proof obtains \(\Gamma\) by applying the skew-Hermitian projection
to a real basis of the matrix space. A bound on the basis coordinate
maps gives a bound for the derivative of the profile in any
skew-Hermitian direction. Near the identity, the local inverse of the
matrix exponential gives a skew-Hermitian logarithm with norm at most
twice \(\|k-1\|\). The argument uses local injectivity of the exponential
on the adjoint and the negative of the logarithm, as in
`UnitaryPolynomialLipschitz`. The derivative identity from
`ComplexJacquetTorus` and the mean-value inequality give the bound along
the exponential path. Away from the identity, the supremum norm bounds
both evaluations and the logarithm neighborhood gives a positive lower
bound on \(\|k-1\|\).
