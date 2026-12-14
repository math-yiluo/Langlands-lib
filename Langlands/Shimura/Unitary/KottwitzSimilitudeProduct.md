# Similitudes in product coordinates

`SimilitudeProduct` records a ring equivalence from an algebra with involution to a family of matrix algebras and a map from the scalar ring to the product of the multiplier rings. The maps must respect adjoints and scalar matrices. The resulting group comparison is an algebraic and topological step in the passage to the similitude products in Clozel §6.1, pp. 282–285.

The equation $a\sigma(a)=s$ holds exactly when it holds after applying the ring equivalence and projecting to each factor. `components` therefore maps a similitude to a tuple of similitudes. If the scalar map on units is injective, this determines the original point. Conversely a tuple whose multipliers come from one scalar determines a matrix unit by the inverse equivalence, and that unit paired with the scalar satisfies the original equation.

For `equivalence` the original ring maps are assumed to be topological embeddings. They induce embeddings on units, hence on pairs of matrix units and scalar units. The tuple map is continuous by projection to each component. Projecting the tuple back to the two products of units recovers the embedding of pairs, so the tuple map is an embedding as well. This gives continuity of the inverse on the common multiplier subgroup. The two projection formulas are definitional.
