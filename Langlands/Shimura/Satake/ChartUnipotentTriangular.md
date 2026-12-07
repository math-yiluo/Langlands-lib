# Leading terms for left translation and the Lang map

The theorem `chartUnipotentTriangular` proves `ChartUnipotentTriangularStatement c`. Fix a
homeomorphism `e` from the skew strictly upper triangular matrices onto the chart
unipotent subgroup that satisfies `IsChartUnipotentCayley c e`. This hypothesis is used
in two ways. First, the matrix coordinates of `e X` are the Cayley matrix
\((1+X/2)(1-X/2)^{-1}\) of `X`. Second, `e.symm u` is the upper Cayley series with
parameter \(-1/2\) applied to the strictly upper triangular matrix \(u-1\). Since
\((1-X/2)(1+X/2)^{-1}\) is inverse to the Cayley matrix of `X`, the inverse `(e X)⁻¹` has
the Cayley matrix of \(-X\) as its coordinates.

The module also proves `chartPoints_isTopologicalGroup c`: the chart identifies the
completed algebra at the place above `p` with a finite product of matrix algebras, so
`A` is finite-dimensional over `K`, hence over `ℚ`, and the local points form a topological
group.

Conjugation by a torus point preserves the chart unipotent subgroup, because that subgroup
is the kernel of the torus projection on the Borel subgroup. Hence
\(L_t(u)=t^{-1}u^{-1}tu\) is a self-map of the subgroup. It is continuous because the local
points form a topological group. Torus points have diagonal coordinates, so
`chartAdInv c t` preserves every depth.

All depth estimates come from the identity
\(ax-by-(a-b+(x-y))=(a-b)(y-1)+(a-1)(x-y)\). If \(a-1\) and \(y-1\) are strictly upper
triangular and \(a-b\) and \(x-y\) have depth \(d\), the right side has depth \(d+1\).
By `upperMatrixCayley` with parameter \(1/2\), the Cayley matrices of `X` and `Y` differ by
\(X-Y\) up to depth \(d+1\) whenever \(X-Y\) has depth \(d\).

- For left translation by a unipotent point `a`, take both factors \(a\) and \(b\) equal to
  the coordinates of `a`, and \(x,y\) equal to the Cayley matrices of `X` and `Y`. The
  product difference agrees with \(X-Y\) up to depth \(d+1\).
- For the Lang map, take \(a,b\) to be the images under `chartAdInv c t` of the Cayley
  matrices of \(-X\) and \(-Y\), and \(x,y\) to be the Cayley matrices of `X` and `Y`. The
  difference \(a-b\) agrees with \(-\operatorname{Ad}(t^{-1})(X-Y)\) up to depth \(d+1\),
  so the product difference agrees with \((X-Y)-\operatorname{Ad}(t^{-1})(X-Y)\).

In both cases, the output points minus the identity are strictly upper triangular.
Applying `upperMatrixCayley` with parameter \(-1/2\) to the inverse Cayley series then
changes the difference only by a term of depth \(d+1\). This gives the linear parts `id`
and \(X\mapsto X-\operatorname{Ad}(t^{-1})X\) required by `HasChartLinearPart`.
