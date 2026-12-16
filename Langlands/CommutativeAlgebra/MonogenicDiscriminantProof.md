# Comparing the two discriminants by evaluation

`Langlands.CommutativeAlgebra.monogenicDiscriminant` proves
`MonogenicDiscriminantStatement`.

Embed the domain $R$ into an algebraic closure of its fraction field. The
monic polynomial of degree $n$ now has $n$ distinct roots $z_i$. Evaluation
at them gives a family of algebra homomorphisms out of the quotient. The
matrix $V$ of evaluations on the power basis is the Vandermonde matrix,
invertible by distinctness of the roots.

For any element $x$, let $M$ be its multiplication matrix after applying the
embedding entrywise. Expanding products in the basis gives $VM=DV$ with
$D$ diagonal, its entries the evaluations of $x$. Invariance of trace under
conjugation gives the trace as the sum of these entries. Applying this to
products of basis vectors identifies the mapped trace matrix with $V^t V$,
so the trace discriminant maps to $\det(V)^2$.

Mapping the resultant of $P$ and $P'$ gives the product of the values of
the derivative at the roots. Each value is the product of the differences
$z_i-z_j$ over $j\ne i$. Pairing opposite ordered pairs introduces one
minus sign for each of the $n(n-1)/2$ unordered pairs, giving exactly
$(-1)^{n(n-1)/2}\det(V)^2$. Cancel the sign in the defining resultant
identity for the polynomial discriminant and use injectivity of the
embedding. The quotient need never be a field.
