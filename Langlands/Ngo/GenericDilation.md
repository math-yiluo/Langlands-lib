# Equivariance on a geometric generic point

`GenericDilation.equivariant` gives an affine test for the dilation
compatibility used in Ngô §§1.1 and 2.2.3. Let the multiplicative group
act on two affine schemes over a ring, with source coordinate ring $B$
a domain. To prove a map between them is equivariant, it suffices to check
all units and all injective points of $B$ in algebraically closed fields
that are algebras over the ground ring.

Use the universal pair given by the inclusion of $B$ into $B[t,t^{-1}]$
and the Laurent variable. The inclusion is injective by evaluation at $1$.
The Laurent ring embeds in an algebraic closure of its fraction field.
Apply the hypothesis there and cancel the embedding by injectivity on
coordinate functions of the target. This gives the identity for the
universal pair. Substitution yields it over every test algebra, and affine
restriction detects equality over an arbitrary scheme. This argument does
not require the ground field to be infinite or the test scheme to be reduced.
