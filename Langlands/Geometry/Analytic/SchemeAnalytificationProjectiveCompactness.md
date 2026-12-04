# Bounded charts of a projective analytification

Let \(K\) be a complete nontrivially normed nonarchimedean field. For each
standard affine chart of \(\mathbb P_K^n\), `projectiveChartPresentation`
presents its actual coordinate ring by the \(n\) ratios with denominator
\(X_j\). The affine chart isomorphism gives the corresponding isomorphism
of coordinate rings over \(K\). `projectiveBoundedChart` is the image in
the analytification of the radius-one affinoid spectrum for this polynomial
presentation. The map to the analytification uses the identity on the chart
coordinate ring and the inclusion of that affine open.

For any analytic point, choose a projective affine chart containing its center
and realize the local point by an algebra map to a normed residue fraction
field. The values of the coordinate ratios form a vector with one coordinate
equal to \(1\). Choose a coordinate of maximal norm as the new denominator.
All the new ratios have norm at most \(1\), and the algebraic chart comparison
identifies the two presentations as morphisms to projective space from the
spectrum of the same field. They thus give the same glued analytic point,
now in the bounded chart by the generator-bound criterion.

The bounded charts are compact images of affinoid spectra and form a finite
cover, giving `compactSpace_projectiveAnalytification`.
`compactSpace_analytification_of_isHProjective` applies this result to a
locally finite-type scheme with a closed immersion into finite-dimensional
projective space over \(K\). The immersion is finite, and its analytification
is topologically proper by `isProperMap_analytification_of_finite`. The inverse
image of the whole projective analytification is therefore compact. The base
field, field-valued chart points and schemes use the same universe.

The result is the projective case of Berkovich, *Spectral Theory and
Analytic Geometry over Non-Archimedean Fields* (1990), Theorem 3.4.8(ii), p. 67.
The proof uses the reduction by a closed projective immersion from Proposition
3.4.7(3), pp. 66–67, and supplies the projective-space compactness step using
the bounded affinoid charts of Theorem 3.4.1, pp. 63–64.
