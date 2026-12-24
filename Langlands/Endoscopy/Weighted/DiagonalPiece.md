# Homogeneous expressions on the diagonal pencil

Two rational chart functions can satisfy the transition law of a section without coming with explicit bounds on polynomial representatives. For uniform interpolation we construct a subspace with such bounds directly from the homogeneous coordinates of the pencil.

`Piece s r m x y` records a common expression of degree $m$ over the splitting field. Its degree-one generators on the ordered pair of charts are $(t_s,1)$, $(1,t_r)$ and $(z_{s,\sigma},z_{r,\sigma})$. The constants have degree zero. Products add degrees and sums preserve a common degree. This construction allows padding by a power of the second generator, which leaves the first function unchanged and increases the vanishing at the second marked fibre.

By induction on the expression, `Piece.representative` gives a polynomial of total degree at most $m$ representing the first function. Symmetry gives the same bound for the second. When the charts are distinct, substitution of $1/t_r$ and $z_{r,\sigma}/t_r$ in the first function and multiplication by $t_r^m$ gives the second on the overlap. The formula holds on the generators and respects the two operations.

Galois transport permutes root coordinates and transports constants. Deck transformations rescale the root coordinates by constants. Both operations therefore preserve the relation, as does summing Galois translates. The rational pairs satisfying this relation form the deck-stable submodule `boundedSections m` of `sections m` by the transition formula. Only this inclusion is used, with no assertion that every section has a homogeneous representative.
