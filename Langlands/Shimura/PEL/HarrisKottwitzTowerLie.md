# The tangent space of an abelian kernel tower over a field

Let $B$ be an abelian scheme over a field $k$ of prime characteristic $p$.
`towerLie` is a $k$-linear equivalence from `FieldLie k B` to the dual of
`(B.pDivisibleGroup p).CotangentSpace`.

The first positive level is the kernel of multiplication by $p^1$.
Its inclusion induces an isomorphism on global Lie sections by
`torsion_lieMap_bijective`. The inverse gives a Lie section on the kernel.
Evaluation identifies this section with a linear functional on the global
cotangent sections. As in `KernelLieSections`, the spectrum has just one point,
so a functional on the full open extends uniquely to the sheaf, with the
empty open contributing no choices. Transport along the canonical isomorphism
of global functions with $k$ gives the field-linear equivalence. The proof of
surjectivity transports a field-valued functional back along the inverse ring
isomorphism.

`towerLie_map` expresses compatibility with an endomorphism of the tower
and an endomorphism of the Lie sheaf whose actions commute with the first
level inclusion on Lie sheaves. It follows by `GroupScheme.lieMap_eval`.
For an endomorphism of $B$, `towerLie_integral` obtains this square by
applying the Lie functor to `torsionMap_ι`.
