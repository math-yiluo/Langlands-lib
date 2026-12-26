# Comparing twisted L-spaces across real components

`kDual_spec` proves [KDualStatement](KDual.md). It implements the common
$L$-group of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.1.11 p. 16, and compares the equation of I.1.5 p. 9.

Apply [the pinned dual comparison](DualComparisonProof.md) to the based
identification from the source to the target. By [equivariance for the
star action](KPinnedProof.md) the map on complex sections intertwines
the actions of each Weil element. `SemidirectProduct.congr` therefore
supplies the isomorphism over the identity of the Weil group. Uniqueness
follows from uniqueness on pinnings and the coordinate formula. The same
argument applied to composites, with the composition law for the based
comparison and associativity of maps on sections, proves coherence.

The pinned comparison intertwines the pinned twists. Invert both actions to
obtain the identity for the dual twists in the inverse convention. On the
$L$-groups decompose an element into a dual point and an element of the
Weil section. Intertwining holds on the first factor by the group scheme
identity and on the second by the extension property.

Use the [transported cocycle](KTripletProof.md) on the target. The torus
formula for the pinned comparison identifies its values after passage to
dual points. Multiplicativity and preservation of the Weil projection
then intertwine the central shifts. Applying the injective comparison to
the original conjugation equation gives precisely the new equation.
