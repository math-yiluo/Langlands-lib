# Geometric points of the product isogeny

`CoverProduct.baseChange_isogeny` transports the isogeny along the canonical comparison of base change with the binary product. The two maps in the resulting product are exactly the base changes of the original maps.

For a test scheme and a fixed target point, `pairFiber` identifies pairs in the fibre with lifts through the product morphism. The equivalence `fiberSections` sends such a lift to the section of the ordinary scheme pullback given by the lift and the identity.

Over an algebraically closed field, each such pullback for an isogeny is finite and surjective over the field. A closed point thus yields a section, and the set of sections is finite by `finite_sections_of_isFinite`. Applying this to all geometric points for surjectivity and to the identity for the kernel gives `CoverProduct.residue`. Frobenius acts by precomposition and therefore preserves multiplication and commutes with the two maps.
