# Lifted coordinate signs and spin monomials

`RealSpinCover.signs` is the full preimage of the diagonal matrices with
entries in $\{1,-1\}$. It lies in the orthogonal preimage and is finite.
A choice of lift for each sign pattern and multiplication by the scalar
kernel suffice to enumerate it. Every element commutes with every canonical
positive diagonal lift. Indeed the two products are lifts of the same map
on logarithmic coordinates and agree at zero.

The following calculations are internal consequences of the Clifford basis
formulas and the covering structure. Let $b_S$ be the spin basis element of
an even subset $S$. Conjugation of the Clifford unit of $b_S^{-1}$ by the
$i$th basis vector acts by $-1$ for $i\in S$ and by $1$ otherwise. This follows
coordinate by coordinate from `realCliffordScalar_reflect_coord`. Multiplying
by the same vector and using the spin action gives the diagonal projection
of $b_S^{-1}$ with those entries. For this calculation, injectivity of the
vector inclusion follows by changing the quadratic form to zero and using
the exterior algebra. It also implies that the Clifford unit determines the
spin element.

`basis_inv_conjugate` shows that the image of $b_S$ in the cover is conjugate
to its inverse within `signs`. If $b_S$ differs from its inverse then $S$ is
nonempty and $b_S^2$ is the nontrivial scalar sign, since its projection is
the identity. A lift of the reflection at any index in $S$ then exchanges
$b_S^{-1}$ and $b_S$ by the Clifford calculation above.
