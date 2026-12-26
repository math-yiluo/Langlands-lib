# Inertia and regular reduction of a finite diagonal lift

Write $E$ for the function field of the diagonal cover, $T$ for the
finite Galois field of the lift, and $C$ for the integral closure of
the first cover chart in $T$. For a prime $q$ of $C$, `reductionAt` is
the toral vector over the residue field obtained by applying the canonical
map from $C$ to the integral character values. By the kernel of that
map, the vector is regular exactly when no root value belongs to $q$.

`inertia_fixes` uses the definition of inertia in $\operatorname{Gal}(T/E)$.
For every integral element, the difference from its translate belongs
to $q$, so the residue map is invariant. The evaluation identity for
`GenericLift.reduction_action` now says that the Weyl element attached
to the automorphism fixes the reduced vector.

Suppose the ambient Weyl group order is invertible in the constant
field. Its image in the residue field is still a unit. For a regular
reduced vector, `ToralGaloisAction.unique` compares the action just
obtained with the identity in the same Levi Weyl group. The two agree
on the whole character lattice. The embedding `coverWeyl` is injective,
so the automorphism is trivial. This proves `inertia_eq_bot`.
