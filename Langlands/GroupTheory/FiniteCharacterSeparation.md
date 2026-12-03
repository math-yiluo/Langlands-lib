# Character separation on finite abelian quotients

`eq_top_of_forall_eq_one` is the annihilator criterion for a subgroup of the
complex character group of a finite abelian group. The inverse of Mathlib's
`CommGroup.subgroupOrderIsoSubgroupMonoidHom` takes the annihilator of a
character subgroup, its common kernel. If the common kernel is trivial,
the character subgroup annihilates the trivial subgroup and is therefore
the whole character group.

In `exists_eq_of_separating`, \(K\) is a normal subgroup of finite index of \(G\)
containing all commutators, and \(Y\) is a group with a homomorphism into the
characters of \(G\) trivial on \(K\). The characters descend to \(G/K\) and form
a subgroup there. If their common kernel in \(G\) is \(K\), the criterion on the
quotient shows that every character of \(G\) trivial on \(K\) is in this image.
