# Testing a shifted toral class in the ambient group

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152, uses the transported ambient central term in \(\varphi(y,X)\). On p. 153 before (3), the smaller Levi is identified using the comparison with the barred group. The following two calculations allow a comparison in ambient coordinates while keeping track of the smaller group.

## The center

Fix a field extension, Lie diagram, inner data and [shift](DiagramLeviShift.md) `D`. For a morphism `i` from the lower Levi to a group `G`, `D.CentralOver i` means that every barred central cocharacter, transported by `D.center`, included in the lower Levi and then mapped to the geometric ambient group, defines a central morphism there.

* For affine connected reductive `G`, it suffices that every relative root for the composite split torus map pair to zero with each transported cocharacter. `centralOver_of_roots` applies the root annihilator criterion.
* For a pinned ambient group and a compatible cocharacter map, `centralOver_of_torus` uses membership of the images in its central lattice. In a [forward restriction](DiagramForwardShiftRestriction.md) the equality of the two center maps after inclusion proves this membership.

For affine `G` locally of finite type, `bracket` proves that the geometric toral vector of any transported central coordinate, mapped into the ambient Lie algebra, has zero bracket with every ambient vector. On a pure cocharacter this follows by differentiating the central morphism and using compatibility of brackets with field extension. Linearity and induction on tensors give the general result.

Assume further that the ground field has characteristic zero and `G` is connected reductive. Given `CentralOver` and a rational vector satisfying `IsDiagramCentralLie` at the transported coordinate, `ambient_central` identifies its scalar extension with the geometric toral vector. Injectivity of scalar extension gives Lie centrality in `G`. The full scheme centralizer is then `G`.

## The orbit

For a morphism to a pinned ambient group with monic underlying morphism over the base and a compatible cocharacter map, `mem_via_ambient` tests membership of a lower rational vector in the shifted stable toral class. One maps the vector to the ambient group and compares it with the toral vector obtained using the composite cocharacter map. The geometric conjugator must come from the lower Levi. Naturality of the adjoint action and of toral vectors, followed by injectivity on Lie algebras, proves equivalence. This calculation is independent of `CentralOver`.
