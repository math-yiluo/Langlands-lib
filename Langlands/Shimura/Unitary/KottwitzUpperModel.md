# The extended unitary model

`FrobeniusExtension.upperModel` constructs the upper similitude model for a quadratic system of unitary coordinates over a local field $F$. It uses the common cyclic scalar algebra $L$ over the rational completion $k$. This gives the local factors needed for the similitude product comparison in Clozel §6.1, pp. 282–285.

Write $M$ for the original product of coefficient fields. The algebra $M\otimes_k L$ is reduced because both algebras are formally étale and the base is a field. Inertia fixes its geometric evaluations by the product and tensor properties. `upperUnitary` therefore uses its field factors, the involution acting on the first tensor factor, and the antidiagonal form. Inclusion of $M$ intertwines the two involutions.

The scalar map in field coordinates comes from $F\otimes_k L\to M\otimes_k L$. It is a closed embedding because the map is injective and linear between Hausdorff topological vector spaces over the rational completion with finite-dimensional source. `upper_fixed` transfers the tensor fixed-point calculation through the two coordinate equivalences. The construction allows the multiplier and coefficient fields to lie in different universes.
