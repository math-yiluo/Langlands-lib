# The Galois action through a splitting field

Let the diagram group have a pinning over a Galois extension $K/F$ and let $L/F$ be a Galois intermediate extension splitting its torus. `DiagramPinned.finiteAction` factors the ordinary action on the geometric root datum through $\operatorname{Gal}(L/F)$. The construction applies in particular to finite splitting fields. It does not require $L/F$ to be finite.

Restriction is surjective. An automorphism fixing $L$ acts trivially on cocharacters since every geometric cocharacter is extended from $L$ and extension intertwines the two actions. The inverse automorphism has the same property, giving triviality on the contravariant coweight component of the root datum automorphism. This component determines the whole automorphism. The resulting kernel inclusion permits descent along restriction.

`DiagramPinned.twist` uses this action for the torus and its based projection for the pinning in `LieTorusTwist`. After lifting to $K$, the inverse of the Weyl correction for the star action gives the required relation. `twist_pin` identifies the projected action on each restriction with the star action, and `twist_weights` identifies the torus action on characters with ordinary Galois transport. When the latter preserves the base, `twist_pinned_weights` gives the same identification for the pinned action.

This supplies the two actions used in the Lie factor calculation for Waldspurger §5.4 from the pinned group and the splitting of its torus.
