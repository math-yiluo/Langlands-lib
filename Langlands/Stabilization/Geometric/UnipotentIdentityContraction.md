# Contraction on the identity part

The change of places in J. Arthur, *A stable trace formula I.
General expansions*, §2, (2.8), involves an ordinary term and
induced terms weighted by relative Weyl orders. For the return on
the unipotent part one can compute their sum by applying linear
functionals to the contractions of the enlarged elliptic vectors.
The calculation here requires the row formula only at unipotent
indices, with the original coefficient there given by the elliptic
coefficient.

`IdentityParts.contracted` is the sum of the contraction against
the unit at the top and the contractions against weighted orbital
integrals on proper Levis. `functional_contract` moves a linear
functional inside a contraction by expanding the finitely supported
product coordinates. `functional_rows` then evaluates the scalar
contraction by the row formula for the enlarged elliptic vector.
This uses elliptic support of its coefficients and preservation of
the unipotent part for elliptic products over unipotent indices.
The vector assigned to an original index must vanish away from
that part.

`coord_contracted` takes a basis coordinate as the functional.
There are finitely many Levis. In the full term the coordinate
picks out a single original index. In each proper term the resulting
scalar is the adjoint restriction entry times the Levi row.
`eq_contracted` applies the unipotent formula at these coordinates
and uses injectivity of the basis representation. This avoids
interchanging a linear functional with an unrestricted sum of
vectors over the original indices. No finiteness of the entire
original basis or elliptic projection away from the identity part
is needed.

Under the product transfer and vanishing laws at these enlarged
parts, `contracted_eq_products` instead evaluates each contraction
by the extended product summands. It factors out the Weyl ratio on
each proper Levi and uses the unit transfer identity at the top.
The result keeps each occurrence of a product separately.
