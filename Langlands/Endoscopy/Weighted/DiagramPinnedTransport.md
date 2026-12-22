# Descent of the pinned actions in a Lie diagram

Let $K/F$ and $L/F$ be Galois with $L$ inside $K$. The five vertices of
`DiagramLieData` carry star actions over $K$. `PinnedTransport` requires an
action of $\operatorname{Gal}(L/F)$ on the ambient datum which induces
the given root chart action on the fixed lattice. For every automorphism of
$K/F$ there must be a diagram transport with the prescribed ambient lift.
This specifies which lift can be used in the existence condition of
`DiagramLieData`.

`DiagramTransport.based_trivial` is the key lattice observation. For an
identity lift, the Weyl-corrected action is trivial on the quotient by
surjectivity, and on the fixed torus and endoscopic torus by injectivity.
The two cover actions are then trivial after their Weyl corrections by
injectivity of the cover maps on cocharacters. A based automorphism in the
Weyl group is the identity, giving the claim at all five vertices.

Applying this observation to the kernel of restriction shows that all five
star actions factor through $\operatorname{Gal}(L/F)$. The construction
`actions` uses a right inverse of restriction to descend these homomorphisms
and choose transports. For a twist preserving the simple system and a
parameter invariant on the simple coroot orbit sums, `galois` combines
these actions with `DiagramMatchingTori.galois` for a compatible morphism
of tori. The theorem `barred` identifies the resulting barred action on
each restricted automorphism with the original star action, as needed to
test inertia on the barred vertex.
