# The group-like projection

Let $A$ be a commutative and cocommutative finite-dimensional bialgebra over a perfect field $k$ of prime characteristic $p$. Let $D$ be its convolution dual. `groupLikeProjection` is the transpose of the stable Frobenius projection on $D$, transported across the bidual bialgebra equivalence. `groupLikeProjection_pair` expresses this transpose identity. This construction separates the group-like contribution to affine reconstruction by primitive covectors.

Evaluation at a group-like element is an algebra map to the field, so it kills nilpotents. As the projection on $D$ preserves residue classes modulo nilpotents, its transpose fixes each group-like element of $A$.

Suppose further that $k$ is algebraically closed. By `CoalgebraDescent.exists_isGroupLikeElem_of_algHom` every $k$-point of $D$ is evaluation at a group-like element. Therefore a functional annihilating the group-like span is nilpotent by the Nullstellensatz. The projection on $D$ kills such a functional, so it annihilates the image of the transpose. The double annihilator identity gives `groupLikeProjection_mem`, which puts this image in the group-like span. In particular two algebra maps agreeing on the group-like elements agree after precomposing with the projection.

Finally `exists_extension` realizes a multiplicative character of the group-like elements with values in any commutative $k$-algebra by an algebra map out of $A$. The projection lands in the image of the monoid algebra of group-like elements, whose evaluation homomorphism is injective by linear independence. Inverting evaluation on this image and applying the linear extension of the character gives the required map.
