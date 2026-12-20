# Integral points of the ambient torus in geometric coordinates

`LieIntegralChart.integralTorus` is the subgroup of rational points of $G$
obtained by intersecting the integral points of the local field model $H$
with the inverse image of the geometric torus. The latter is the range of
`LieIntegralChart.incl` over $K$. This description lets us evaluate
characters given in lattice coordinates directly on elements of the
integral group.

Suppose the split torus over the integers of $E$ maps to the extended
model by a closed subgroup embedding $i$. Then `incl_injective` holds.
Indeed, the generic morphism is the base change of $i$ between two
isomorphisms. Closedness survives base change, so the underlying map in
the over category is a monomorphism. We can thus cancel it on points
after applying the affine point base change equivalence. The point
coordinates of a split torus recover the units via the global sections
isomorphism for the spectrum of $K$. Equality of the resulting lattice
characters on the basis gives equality on the whole lattice by linearity.

`coordinates` chooses preimages of the geometric points in the intersection.
Injectivity gives multiplicativity and uniqueness. `incl_coordinates`
recovers the scalar extension of the original point. If the inclusion
intertwines the lattice and geometric Galois actions, `coordinates_fixed`
follows by applying injectivity to the invariance of a rational point
under conjugation of its coefficients.
