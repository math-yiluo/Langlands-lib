# Multiplication of framed torsors

For an affine, flat, locally finitely presented commutative group
scheme \(J\) over the disc, `Picard.commGroup` equips the framed
torsor classes over each test algebra with a commutative group
structure. The construction assumes `TwistedTorsorStatement` to
obtain contracted products. It implements the multiplication of the
local Picard functor in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.3, pp. 41–42, before restriction of scalars.

`Framed.product` takes the image of the two frames in a contracted
product of their torsors. Equivariant isomorphisms of the factors give
a frame-preserving isomorphism of any two such products. The braiding
and associator preserve the induced frames, giving commutativity and
associativity on classes. `Picard.mul_mk` allows any contracted product
to compute the multiplication.

The class of the identity loop is the neutral element. More generally,
`Picard.mul_loop` identifies multiplication by the class of a loop with
translation of the frame, using the trivialization of the first torsor.
In particular `Picard.loop_mul_loop` recovers the product of two loops.
The inverse torsor retains the frame and inverts the action. Evaluation
sends the pair of equal frames to the identity, so its class cancels
the original class. A choice of such inverses completes the group law.
