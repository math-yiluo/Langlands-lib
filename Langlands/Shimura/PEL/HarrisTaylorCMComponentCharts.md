# The norm-one component charts of the Harris CM level

The complex level `cmHarrisComplexPoints` is the quotient of
\(X\times G(\mathbb A_f)\), with \(X=G(\mathbb R)/K_\infty\), by the
rational similitudes acting on the left and the compact open level
\(K_f\) acting on the right. This module writes it as a disjoint sum of
quotients of the unitary domain \(X_1\) by the lattices
`cmHarrisComponentLattice`.

`CMHarrisChartIndex` is the set of orbits of the rational similitudes on
pairs consisting of a coset in \(G(\mathbb R)/G^+\), with \(G^+\) the
positive-multiplier subgroup `harrisPositiveSubgroup`, and a coset in
\(G(\mathbb A_f)/K_f\). Each index has a chosen representative pair
\((t,g)\), given by `cmHarrisChartArchimedean` and
`cmHarrisChartFiniteAdelic`. The Library map
`cmHarrisComponentProjection D C U t g` sends the class of \(y\in X_1\)
to the class of \((ty,g)\).

`cmHarrisComponentProjection_injective`: equality of the images of two
points of \(X_1\) supplies a rational similitude \(\gamma\) with
\(g^{-1}\gamma g\in K_f\). Its real multiplier is positive because
\(\gamma\) also preserves the coset \(tG^+\). Compactness of the finite
level then gives multiplier one
(`cmHarris_component_multiplier_eq_one`). Hence \(\gamma\) lies in
`cmHarrisRationalComponentGroup`, and its conjugate by \(t^{-1}\) is an
element of `cmHarrisComponentLattice` relating the two points.

`isOpenMap_cmHarrisComponentProjection`: the projection
\(X\times G(\mathbb A_f)\to\) `cmHarrisComplexPoints` is open, because
the saturation of an open set is a union of its translates by rational
similitudes and by elements of \(K_f\). The unitary domain maps openly
into \(X\) (`isOpenMap_harrisUnitaryDomainInclusion`), and the coset of
\(g\) is open since \(K_f\) is open. Hence each chart map is open.

`cmHarrisComponentChart` is the homeomorphism from the disjoint sum over
`CMHarrisChartIndex` of the lattice orbit quotients onto
`cmHarrisComplexPoints`. The map is a bijection. Injectivity across
different summands follows because the image of the summand at an index
lies over that index. Surjectivity holds because every class can be
translated into the chart of its index by the positive-multiplier
normalization `exists_harrisUnitaryDomain_translate`. The map is
continuous and open, hence a homeomorphism.
`cmHarrisComponentChart_apply` records that on each summand it is
`cmHarrisComponentProjection`.

The double quotient and the positive-multiplier real domain are those of
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties*, §III.1, printed p. 92
(`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`).

`isOpenMap_cmHarrisComplexProjection` gives openness of the quotient projection on the full product of the symmetric domain with the finite adelic group.
