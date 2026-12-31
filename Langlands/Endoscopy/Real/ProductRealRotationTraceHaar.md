# Positive measure of a regular elliptic row

For a rotation model of signs $z$, `nonzeroSlice` consists of points on the norm-one group in `regularLocus` where the specified intrinsic row `regularSlice` is nonzero. The first condition is automatic because `regularEntry` uses zero outside the locus.

Take the weight $b=\operatorname{stableWeight}(k)-\rho$ for a strictly decreasing positive sequence $k$. Assume the model is a topological isomorphism onto the special orthogonal group, the compact Cartan is preconnected, the frame forms are real linearly independent and the given roots form a Cartan positive system. Let $\mu$ be positive on every nonempty open set, as holds for Haar measure. Then the following are equivalent for any assignment $y$ of plane signs.

* The positive plane counts of $y$ and $z$ coincide.
* `nonzeroSlice` has nonempty interior.
* `nonzeroSlice` has positive $\mu$-measure.
* The row is not almost everywhere zero for $\mu$ restricted to `regularLocus`.

The equivalences are `nonempty_interior_nonzeroSlice_iff`, `measure_nonzeroSlice_pos_iff` and `regularSlice_not_ae_zero_iff`. They concern the prescribed scalar function, independently of whether a representation has this trace density.

## Proof

A nonzero entry has selected regular coordinates in some chart. `realEllipticWeylSum` forces the sign assignment to have the positive count of this chart. `realEllipticSignature` equates the count in any such chart with that of $z$.

Conversely, use `exists_ordered_chart` with the assignment $y$ itself. In this chart the signs of the chart and the desired row agree even on the distinguished plane. Hence `dense_nonzeroCoordinates_square` gives simple coordinates with a nonzero entry and a regular square. Openness of `nonzeroCoordinates` and `twistedChartSaturation_mem_nhds` give a neighborhood in the determinant minus one coset. On this neighborhood `regularEntry_conjugate` and `regularEntry_eq` identify the entry with nonzero values from the chosen parameter set, using $b(\mathrm{none})=0$.

Pull back along the homeomorphism `negativeCoset`. This gives nonempty interior and hence positive measure. Finally, `ae_restrict_iff'` identifies vanishing almost everywhere on the measurable regular locus with nullity of `nonzeroSlice`.
