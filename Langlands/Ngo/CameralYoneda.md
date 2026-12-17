# Group-valued Yoneda construction

Let $J$ be an affine group scheme over $R$, with chosen coordinate algebra
$O$ from `Lie.coordinateAlgebra`. Its universal point `Cameral.univ` is the
point corresponding to the identity on $O$. Naturality of coordinates
shows that the coordinate map of each point specializes the universal
point to it (`map_univ`). In particular the coordinates `pointComul` of
the product of the two universal points in $J(O\otimes_R O)$ specialize
it to that product (`map_pointComul`).

For any functor of groups $F$ on $R$-algebras, `exists_of_univ` takes a
point $v\in F(O)$ satisfying the product identity over $O\otimes_R O$ and
constructs a natural homomorphism from the point functor of $J$ to $F$.
It sends an $A$-point to the specialization of $v$ along its coordinate
map. For two such points the induced homomorphism $O\otimes_R O\to A$
specializes the product identity to multiplicativity. This gives a group
homomorphism on each test, and naturality follows by composition. This
is the covariant Yoneda construction with the group law checked on a
universal pair, used for the fixed Weil restriction in the cameral
comparison.
