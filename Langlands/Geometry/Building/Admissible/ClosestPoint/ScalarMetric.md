# Metric image of scalar extension

`IsGaloisScalarExtension.closed_convex_range` proves that a scalar-extension
map is injective and has closed, geodesically convex image in a
nonpositively curved building with the root-distance metric.

The linear part on reduced apartment directions is the split-torus
base-change isomorphism, followed by the injection on reduced directions
induced by the inclusion of split tori over the extension field. The positive
ramification factor scales this composite. The comparison of cocharacter
maps is checked on pure tensors.

The root distance is the norm of the reduced displacement. On a common
apartment for two points downstairs, their images have distance given by
the norm of the image of that displacement. Since the linear part is
injective between finite-dimensional real normed spaces, its upper and
lower norm bounds give uniform distance bounds on the whole building.
Completeness of the downstairs root-distance metric, obtained from the
retraction distance, then gives closedness. The straight segment in the
common apartment maps to the geodesic upstairs by its two distances from the
endpoints, which gives convexity.

`KPApartmentData.chart_line_dist` computes the speed of a lattice line in
a translated apartment. If the chart has linear part $L$, the speed in
direction $\nu$ is $\lVert L(1\otimes\nu)\rVert$. The proof subtracts the
two affine coordinates and applies the root-distance norm formula.

`existsUnique_nearestInDomain` transfers nearest-point existence and
uniqueness on a closed convex range to the domain of the injection.
`smul_minimizes_range_distance` proves equivariance of minimization by
applying the inverse of the translating isometry to each competitor.

The scalar-extension chart formula comes from Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §7.9.2. The metric ingredients
are §4.2 and Proposition 1.1.20, with the corresponding revisions in the
authors' corrections of 1 November 2024. The closed convex image is used
in the paragraph preceding Lemma 14.8.3.

The pure-tensor calculation uses `scalarExtensionDirection_tmul` from `Admissible.ScalarExtension`.
