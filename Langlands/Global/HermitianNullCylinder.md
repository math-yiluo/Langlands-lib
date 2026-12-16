# Null stabilizer cylinders

For a unit symmetric coefficient, `finiteFrameNullChart` is the triangular
chart on the finite adelic null stabilizer with central correction formed
using the image of $1/2$ from $\mathbb Q$. The corresponding real chart
uses the real number $2^{-1}$. The two charts together, after pairing
like coordinates, give `adelicFrameNullChart` because the rational half
maps to the real half.

For σ-finite product measures on each of the line, shift and skew spaces,
`adelicFrameNullMeasure_prod` applies `triangularGroupMeasure_prod` to
express the adelic measure as $\kappa_\infty\times\kappa_f$, the product
of the two measures in these separate charts.

Suppose also that the rational algebra is simple, the adelic line measure
is two-sided invariant, the shift measure is additive Haar and the skew
measure is translation invariant. Then `adelicFrameNullMeasure_invariant`
and σ-finiteness in the measurable chart give inversion invariance by
`invInvariant_of_biinvariant`.

For a real stabilizer family $d$, a parameter set $V$ and a finite adelic
ambient subgroup $C$, `adelicFrameNullMeasure_cylinder` gives the mass of
the elements whose real inclusion lies in the inverse of the inclusion of
$d(V)$ and whose finite inclusion lies in $C$. It is

$$
\kappa_\infty(d(V))\,\kappa_f(j_f^{-1}(C)),
$$

where $j_f$ is the finite null stabilizer inclusion. This is the inverted
cylinder identity in `TriangularProductMeasure` applied to the two subgroup
inclusions. It imposes no coordinate shape on $C$.
