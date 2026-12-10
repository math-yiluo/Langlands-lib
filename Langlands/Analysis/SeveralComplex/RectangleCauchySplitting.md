# Cauchy splitting across a vertical cut

Let the parameter \(p\) belong to an open set in a finite-dimensional
complex normed space. A function of \((p,z)\) analytic near the product of
that parameter set and a closed rectangle admits an additive splitting on
the open rectangle. One term is analytic to the left of the right edge,
and the other is analytic to the right of the left edge. Both use the open
strip between the horizontal edges.

The first term uses the bottom, top and right integrals in the rectangular
Cauchy formula. The second uses the left integral with the opposite sign
to its orientation in that formula. Each assignment keeps the kernel
singularity away from the integration segment on the term's domain. On a
small closed parameter ball, joint continuity gives an integrable constant
bound on the segment. Differentiation under the integral and the
analyticity of complex differentiable functions give analytic dependence
on all the complex coordinates.

On the smaller half-strips each integration segment stays at least the
prescribed margin away from the kernel singularity. If the function is
bounded by \(M\) on the parameter set times the closed rectangle, the norm
of each integral is bounded by the segment length times \(M\) divided by
the margin. Summing the segment bounds and including the Cauchy
normalization gives the uniform bound for each term.

For a compact parameter set and a compact vertical face,
`exists_open_product_neighborhood` supplies a tube around the face.
`exists_rectangle_neighborhood` chooses a rectangle with strict margins
inside the tube. Its splitting thus
applies on the intersection of open neighborhoods of the closed
half-strips, with the overlap inside the prescribed initial open.
Replacing one coordinate by a continuous complex linear equivalence
carries this construction to a cut in a chosen coordinate direction.

This is the additive scalar splitting used for adjacent boxes in
Cartan's compact acyclicity argument.
[Cartan, exposé 19, §2](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
