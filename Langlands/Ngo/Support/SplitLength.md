# Finite decompositions into simple retracts

In the support argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.3 and 7.6.2, one groups the simple constituents of geometric perverse cohomology by their supports. `SplitLengthStatement` gives the elementary abelian category step that precedes this grouping. It uses `LengthInduction` from `Langlands.Geometry.Perverse.FiniteLength` and the splitting condition appearing in `SplitPerverseDegrees`.

Let $K$ be an object of an abelian category admitting induction by finite extensions of simple objects. Whenever a subobject $A$ of $K$ has a simple quotient $T$, assume both the inclusion and the quotient map split. Then every subobject $L$ of $K$ is a finite sum of simple retracts $S_i$. In `RetractPartition` the projectors sum to the identity, and the inclusion of $S_i$ followed by the projection onto $S_j$ vanishes for $i\ne j$. Every simple quotient of a subobject of $L$ is isomorphic to some $S_i$. Repetitions are allowed, and the empty family accounts for a zero object.

The finite extension step splits the left term off using any of its simple summands, with the zero case automatic. The assertion about simple quotients follows by taking a nonzero component of the map from their chosen section to the finite decomposition.
