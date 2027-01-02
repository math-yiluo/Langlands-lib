# Proof of local descent at a twisted semisimple element

`semisimpleSlice` applies the smooth-image argument of
`SimultaneousTransfer.RegularSlice` at a semisimple point $p$. Let $a$
be its twisted adjoint automorphism. Represent its fixed subgroup by a
closed affine subgroup $Z$. Cartier smoothness in characteristic zero
applies to this full subgroup.

Use the map $(g,z)\mapsto g^{-1}z a(g)$ from $G\times Z$ to $G$.
Its tangent map at the identity sends $(X,Y)$ to $-X+Y+da(X)$.
By `TwistedSemisimple.ker_displacement`, finite geometric outer order
and semisimplicity imply that $1-da$ has the same kernel as its square.
Thus the kernel and image span the Lie algebra. The fixed subgroup
represents the fixed tangent directions over the dual numbers. Together
these facts give tangent surjectivity in `SemisimpleModel.slice_tangent`
for the chart `SemisimpleModel.sliceMap`.

`RegularSlice.near_image` now gives a neighborhood of the identity in
the image while keeping the centralizer coordinate in the prescribed
neighborhood. Apply this to $qp^{-1}$ and multiply on the right by $p$
to obtain twisted conjugacy to $zp$. The stabilizer equation for $z$ at
$p$ implies the equation at $zp$ by cancellation. This proves the local
reduction used in MW I.1.10, lemma (ii), p. 15.
