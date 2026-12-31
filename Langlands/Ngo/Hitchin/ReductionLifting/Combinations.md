# Affine combinations on a square-zero thickening

A `Test` over $S$ consists of a map $\operatorname{Spec} A\to S$ with a square-zero ideal $I$ of $A$. `Same` means that two maps over $S$ agree on $\operatorname{Spec}(A/I)$. Given one map $e$ to $X$ over $S$, the maps with its reduction are expressed as points of the module `M e` via the square-zero `LiftModule` construction.

`Comb a b e x y z` means that $x,y$ have the reduction of $e$ and that $z=e+a(x-e)+b(y-e)$. This formulation expresses the operation without specifying an external origin. Postcomposition preserves the relation by functoriality of the combination of lifts. Pairing preserves it by testing both projections. For precomposition one needs a map of the affine schemes restricting to a map of the specified closed subschemes, and transports coefficients by the ring map. The proof first uses restriction for the extended ideal and then independence of the combination from the lifting data when the same maps are lifts for both ideals.

`point_comb` computes the operation in coordinates with any fixed origin. The coordinate map is injective, and the identity in each chart follows by expanding the chart representative of a combination and the differences from the origin. `Comb.unique` gives uniqueness for given inputs by equality of underlying maps.
