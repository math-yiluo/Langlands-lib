# Root pairs and torus coordinates on the derived cover

`CoverConstruction.system` constructs a `System` for a chart, a simply connected derived cover and a basis of `Chart.corootModule`. This auxiliary structure records the torus coordinates, their preimage property, and a homomorphism from the actual group of determinant-one two-by-two matrices for each root. It also records how these maps project to the ambient group. The construction uses the pinning of the chart and the induced pinning of the cover.

## Comparing the two tori

Write $K=F^{\mathrm{sep}}$, $g=C.g$ and $f=\pi\mathbin{\gg}d$ in diagrammatic order. The map `chartEquiv` identifies rational points after base change with geometric points and then conjugates by $g$. To compensate for this conjugation, `system` postcomposes the base change of $d$ with the inner automorphism defined by the point corresponding to $g^{-1}$. This still represents the derived subgroup. The resulting projection followed by `chartEquiv` agrees with the given $f$ on geometric points.

For this adjusted projection the torus of the cover pinning is isomorphic to the inverse image of the pinned torus. The inclusion square gives the restriction `tmap`. The pullback gives the preimage assertion, including for points in the kernel. Finiteness of the central isogeny and the closed immersion of the derived group imply finiteness on tori, hence injectivity on cocharacters.

Pair the image cocharacters with the chart weights to obtain `coords` in the integral dual of the character lattice. The perfect pairing of the split torus and the chart's weight equivalence preserve injectivity. The coroot compatibility of the induced pinning sends each coroot to the corresponding column of the datum. By `splitSimplyConnectedCorootSpan` the coroots span the cover lattice integrally. Reindexing them proves that the image of `coords` is exactly `Chart.corootModule R`.

Transport the supplied basis back along this equivalence. `TorusK2Cover.pointCoordinates` now identifies points of the cover torus with tuples of units. Its evaluation formula gives the powers in `Chart.corootParameter`. The torus inclusion is monic, so the resulting tuple map into the cover is injective. Evaluating each chart character on a projected coroot gives the required power of the unit by the lattice pairing.

## Normalizing the root maps

A linked pair consists of positive and opposite root parametrizations with the torus actions and rank-one relation. The projection of each parametrization is equivariant for the correct root by derived-cover equivariance. It is finite because the source parametrization is a closed immersion and the projection is finite. The absence of higher roots gives monicity by `HomImage.mono_of_noHigherRoots`, and the equivariant map represents the ambient root subgroup. Composing the relation with the projection and using the inclusion square transports the rank-one relation as well.

The projected positive map has nonzero derivative by monicity. Its derivative and the specified chart vector lie in the same one-dimensional weight space. The proportionality scalar is a unit since the chart vector is nonzero. Scale the positive parametrization upstairs by this unit and choose a linked opposite to obtain the required derivative downstairs.

`specialLinearHom` sends the upper and lower unipotents to these root maps and the diagonal to the corresponding coroot. The matrix `rotation` is the lower-upper-lower word with parameters $-1,1,-1$. Its image squares to the coroot at $-1$ by the rank-one identity. A matrix computation also writes the word in upper-lower-upper order with parameters $1,-1,1$. Together with the derivative normalization and the comparison of root points under base change, this proves `isLift` in the convention of `Chart.IsRootLift`.
