# Compact symmetry of real spin radial convolution powers

`RealSpinCover.IsPositiveSpinRadial` combines spin radiality with vanishing
outside the positive determinant subgroup. These are internal hypotheses
for applying the finite translate smoothing criterion. The polar spin test
of an orthogonally biinvariant compactly supported continuous function has
both properties. They persist under convolution with a two-sided Haar
measure. In fact, for an argument outside the subgroup, at least one of
the two factors in the convolution integrand vanishes. Induction gives the
result for all positive convolution powers on a locally compact second
countable group.

For positive rank `radial_expansion` writes the inverse of a lifted
orthogonal element as $j(s)d^{-1}$, where $j$ is the spin inclusion and
$d$ lies over a diagonal sign matrix. One can take $d=1$ in the positive
component. Apply the spin coefficient expansion at $d^{-1}x$ and collect
terms according to the element $d j(b_S)$ of the finite sign subgroup.
In the positive case every term with nonzero coefficient thus comes from
a basis element, which is conjugate to its inverse in that subgroup.

`IsPositiveSpinRadial.compactSymmetry` combines the expansion with the
lifted Cartan factorization, cyclicity and transpose symmetry. The finite
sign subgroup commutes with the lifted positive diagonal factors. This
provides all the hypotheses of `KPTraceCompactSymmetry`.
