# The derived group of the covering Levi

This is a derived group-scheme input to the change of covers in the normalization problem motivated by Mœglin–Waldspurger I.6.3 (13), p. 164.

Let $S$ be isomorphic to the full inverse image of a cocharacter centralizer under the projection of a simply connected derived cover. For a chosen maximal torus and derived cover of $S$, `simplyConnected_of_preimage` proves that the chosen derived group of $S$ is simply connected.

First `CoverPreimage.exists_preimage_cocharacter` realizes the preimage as a cocharacter centralizer in the simply connected group. Transport along the given isomorphism preserves its range and the monomorphism property. The cocharacter may have a kernel. Passing to its closed split torus image by dominant factorization preserves the centralizer on all test schemes. `simplyConnected_of_centralizer` then applies `splitTorusCentralizerDerivedSimplyConnected`.

Whenever the chosen derived group is simply connected, the central isogeny from its simply connected cover is an isomorphism, recorded as `derivedIso`. Composing with the derived inclusion gives an injection on points over any field extension. Every pointwise commutator factors through that inclusion by the defining property of the scheme-theoretic derived subgroup. The inverse isomorphism lifts each commutator to the cover, so the projection range contains the abstract commutator subgroup.
