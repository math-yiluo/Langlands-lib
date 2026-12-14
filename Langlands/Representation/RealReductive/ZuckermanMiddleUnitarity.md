# Unitarity of middle degree Verma cohomology

For a connected group with compact Cartan, fix a chamber element and the resulting positive system $\Delta$. Suppose the positive roots for $\lambda$ are exactly $\Delta$ and $\lambda-\rho$ is analytically integral. Then `middleVermaModule_unitarizable` gives an invariant positive form on the Zuckerman construction in degree equal to the number of positive compact roots.

The shifted integrality implies that the parameter is imaginary, and the chamber condition gives strict dominance. The signature criterion `lowestVerma_unitarizable_of_concentration` therefore applies. For each finite compact test module the required concentration follows from `lowestVerma_vanish_below` and `lowestVerma_vanish_above`.

`IsIrreducibleMiddleFamily` requires irreducibility on the regular parameters satisfying these conditions and the dominant integral bottom type hypothesis. The internal reduction `family_of_irreducibleMiddle` combines this condition with unitarity, admissibility and the Blattner spectrum to give `IsFundamentalSeriesFamily` in the same degree for the whole chamber.
