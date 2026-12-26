# Proof of the common pinned action

`kPinned_spec` proves [the comparison for real K-spaces](KPinned.md).

For an automorphism $E$ of a split group, lift its image under
`pinningProjection` back to a pinned automorphism $A$. Exactness of the
pinned automorphism sequence puts $E^{-1}A$ in the image of an adjoint
point. This gives fppf inner equivalence. The lift's torus square and
character action witness `InducesBased` for the projected automorphism.
Uniqueness of based transport gives the asserted identification.

Pass from each local isomorphism of the frame to an isomorphism over the
geometric field by `LocalGroupIso.toBaseChangeIso`. If two local maps
differ by conjugation by a section, their scalar extensions differ by the
inner automorphism of the corresponding point. This follows by evaluating
the maps on all test schemes and using the formula for a constant section.
Apply it to the frame and its Galois pullback, using compatibility of
`toBaseChangeIso` with refinement. Apply it also to each of two frames
compared with a representative of their common frame class.

The frame composition identity gives composition of the actual
isomorphisms by the same test on points. Cancelling an isomorphism in
the diagonal case gives the identity. The formula for `SpaceMaps.intertwine`
after division on the right by the shift gives the twist identity on
geometric group schemes.

Based transport now gives frame independence, composition, the simple
support condition and star equivariance. The inner factor from the
shift disappears under based transport. Applying the projection
identification to both component twists gives the required intertwining.
Iterate the identity on the weight lattice. Injectivity and surjectivity
of the comparison give the two implications for powers, since root datum
equivalences are determined by their weight maps.
