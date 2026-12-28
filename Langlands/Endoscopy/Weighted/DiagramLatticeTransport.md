# Transport on absolute tori from the two integral lattices

This is a derived step in comparing the reference words for the normalization problem of Mœglin–Waldspurger I.6.3 (13), p. 164.

`AbsoluteTorus.LatticeMap` uses a bijection between absolute indices preserving Cartan entries, a pullback on the root lattice, and a pushforward on the coroot lattice. The map in each degree is required to carry the indicated generators according to the bijection. `ofHom` obtains these data by restricting the weight and coweight maps of a morphism of root pairings, with the weight map going from the target to the source. `dual` exchanges the two lattices and reverses direction.

`adjoint` acts on a point of the adjoint torus by composing its character evaluation with pullback. This gives `adjoint_root` immediately on each root. `simplyConnected` uses fundamental weight characters of the source. It multiplies the images of the simple coroots at the resulting scalar coordinates. On a simple coroot the product has only one contributing term. `simplyConnected_eval` extends that identity to every element of the coroot lattice by induction on the integral span of the simple coroots. In particular `simplyConnected_coroot` holds also for nonsimple coroots.

The two constructions are homomorphisms on points. Compatibility with actions and differentials is a separate condition for maps of complexes.
