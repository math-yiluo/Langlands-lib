# Exactness of compact highest-weight spaces

A Harish-Chandra intertwiner restricts to a linear map on the highest-weight spaces for the same compact Cartan, positive compact roots, and weight. `GKModule.compactHighestWeightMap` is this restriction.

The maximal compact action is semisimple by compact finiteness and weak continuity. A compact-stable complement to the kernel of a surjective intertwiner is also stable under the complexified compact Lie algebra, since every compact Lie derivative belongs to the span of the compact orbit. The intertwiner is injective on the complement, so the Cartan weight equations and positive compact root annihilation equations lift there. Exactness in the middle follows by reflecting the same equations through an injective intertwiner.

Rank–nullity gives `GKModule.compactHighestWeightSpace_finrank_of_shortExact`. This is the compact multiplicity step used with the primary character conclusion of Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 10.50, printed p. 383, and the multiplicity-one lowest type in Theorem 12.26(c), printed p. 460.
