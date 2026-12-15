# Multiplication on a small finite level

`kpArchimedeanOpenProduct` proves `KPArchimedeanOpenProductStatement`.

First consider a closed subgroup and a compact subgroup of a second countable locally compact Hausdorff group. Suppose that the two commute, have trivial intersection and that every element near the identity can be brought into the first subgroup by right multiplication by an inverse from the second. Multiplication is then an injective continuous homomorphism whose range is open. Restrict its codomain to this range. The source is σ-compact and the range is locally compact Hausdorff, so the open mapping theorem makes the restriction open. The inclusion of the range is open as well.

For the adelic cover, the first subgroup is the kernel of the finite projection, hence closed. Take a covering chart at the identity. By `exists_compactFiniteLevel_subset`, a compact finite level fits inside both this chart and a neighbourhood witnessing the finite-level condition for `U`. Thus it lies in `U`. Its elements commute with the first subgroup by `kpCommute_archimedean_finite`. Any element of the intersection projects trivially on both adelic factors, so injectivity on the chart makes it the identity.

Finally, project a neighbourhood witnessing the new finite-level condition to the linear group. This gives a neighbourhood since the covering map is open. For any covering element sufficiently near the identity its finite projection, viewed as a purely finite adelic point, belongs to this image. A lift in the witnessing neighbourhood belongs to the compact finite level, and removing it leaves an element with trivial finite projection. This gives the required neighbourhood condition.
