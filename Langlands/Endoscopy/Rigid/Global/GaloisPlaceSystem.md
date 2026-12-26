# Finite and absolute Galois orbits of places

This module applies `PlaceSystem` to the cocharacter groups of Kaletha,
*Global rigid inner forms*, §3.7, pp. 44–46. The orbit model uses a fixed
family of embeddings into local algebraic closures. Write $\Gamma$ for
the absolute Galois group of the number field and $D_v$ for the image
of the corresponding decomposition map.

`AbsolutePlaces` is the disjoint union of $\Gamma/D_v$ over all places,
with left translation and distinguished identity cosets. At an index
$i=(E,S)$ the positions are the finite coset spaces over $v\in S$ from
`Index.PlacesAbove`. The action passes through the quotient $q_i$ onto
the finite Galois group. Both systems use the first projection as base.
The stabilizers of the distinguished points are $D_v$ and
$q_i^{-1}(q_i(D_v))$, respectively, by the stabilizer formula for a coset
space. At an admissible level every element of the finite Galois group
fixes some distinguished position. Hence `Index.relations_eq` identifies
the relations defining the plus group with the ordinary augmentation
relations at that level.

`Index.Splits` requires the action on the larger coefficient group to
factor through $q_i$. It persists under refinement. If $\sigma$ fixes a
finite distinguished position, lift its image in $q_i(D_v)$ to $D_v$.
By splitting the lift acts on coefficients as $\sigma$ does, and it fixes
the corresponding distinguished position at every higher level and in
the absolute system. This proves the compatibility criterion for both
inclusions of base places.

`Index.transition` and `Index.toAbsolute` use the resulting lifts of
positions to push divisors forward on the plus quotients. Composition of
lifts produces another lift over the composite inclusion. Independence
of the lift on the quotient gives `transition_comp` for three finite
levels and `toAbsolute_transition` for the maps to the absolute group.
