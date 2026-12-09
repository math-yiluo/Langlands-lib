# Conjugation-invariant profiles in a regular matrix chart

Let \(e(o,t)=a(o)b(t)a(o)^{-1}\) be a local product chart in a group
faithfully represented in a finite product of complex matrix monoids.
In each block, suppose \(b(t)\) is diagonal with entries continuous in
\(t\) and pairwise distinct at a base parameter \(z\).
`MatrixConjugationChartProfilesStatement` gives an open slice neighborhood
of \(z\) on which all the spectra remain simple. On every open product
box in the chart over that neighborhood, a complex function depending
only on the slice parameter is locally conjugation invariant among all
points of the box image.

`matrixConjugationChartProfiles` uses a neighborhood where each diagonal
entry is closer to its own base value than to any other base value in
the same block. Conjugate chart points have equal characteristic
polynomials by `Matrix.charpoly_units_conj`. Evaluating their factored
diagonal characteristic polynomials matches entries, and the distance
inequalities force the labels to agree. Faithfulness then gives equal
slice group elements. Injectivity of the chart at a fixed orbit
parameter gives equal slice parameters.
