# Proof of transport of the common real Weil class

`kTriplet_spec` proves [KTripletStatement](KTriplet.md). The argument makes
the single class of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.1.11 p. 16, explicit in all the pinned
coordinates of a K-space.

Precompose a character of the coweight lattice with the coweight map of the
comparison. Each coroot maps to a coroot by the inverse permutation on
indices. Thus `compareCentre` preserves the full coroot annihilator.
The Galois identity of [kPinned_spec](KPinnedProof.md), evaluated at the
image of a Weil element, gives equivariance. This sends a crossed
homomorphism to a crossed homomorphism. Continuity in a target coordinate
comes from continuity in its image coweight. A boundary defined by $z$
becomes the boundary defined by the transported $z$, so `QuotientGroup.map`
gives `compareClasses`.

On representatives the identity and composition rules follow by
precomposition from the corresponding rules for the pinned comparisons.
Taking the middle component arbitrary and the final component equal to the
first gives an inverse. The coordinate formula determines a cocycle by
extensionality and every class has a representative, proving uniqueness of
the entire family of equivalences.

Finally [realKExistence](RealKExistenceProof.md) identifies a component with
the prescribed real group and twist. Substitution along the group equality
allows the same pinning and triplet there. The finite order witness carries
to any other pinned component by `kPinned_spec`. The transported class and
the chart automorphism determine all the data fields of the real triplet on
that component.
