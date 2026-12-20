# A determinant norm for the finite CM correction

For a quadratic extension `E/K`, with `K` totally real and `E` CM,
`ProductGlobalization.CM.Radical.norm` constructs the `Plane.Norm` of
`ProductTorusDescent` at the place specified by an odd-order radicand.
It uses the canonical inclusion of completed fields and the determinant
norm on their multiplicative groups. This specializes the compatibility
of `ProductCMCompatibility` to the arithmetic situation of
`ProductCMRamification`.

## Comparison at the ramified place

`Axis.project_conj` and `Axis.insert_conj` give both compatibilities of the
induced local involution with the action on ideles. Inserting a fixed
nonzero local element gives an invariant idele. By `CM.fixed_iff` this
idele comes from the base. Projection shows that the local element is in
the image of the completed base. Conversely, an element in this image is
obtained by projecting an included idele and is therefore fixed.

The Galois product formula for the idele norm has two factors, the idele
and its conjugate. At the selected base place the product of local norms
has just one factor by `Radical.unique`. Applying the idele formula to an
element supported at that place proves `Radical.norm_mul`. Since the
involution preserves the valuation, the two factors on the extension
side have equal order. On the base side inclusion doubles the order by
ramification index two. Cancelling gives `Radical.order_norm`, the exact
equality of the base order of the norm and the extension order.

## Global character

`CM.places` restricts infinite places to the given base using its
isomorphism with the maximal real subfield. `Radical.globalize` applies
`CM.globalize_balanced` with this equivalence, `Radical.axis` and
`Radical.norm`. It also proves triviality on the ideles of the specified
base by identifying their image with that of the maximal real subfield
using Galois descent twice.

The assumptions include the extension, a radical at one finite place,
torsion order two, balance and the sign tests for an orthogonal index.
The character is unramified at every finite place of `E`. The theorem
identifies its selected component on all local arguments with the
pullback of the torus correction and computes that correction on all
sign tests. It makes no assertion of automorphic induction.
