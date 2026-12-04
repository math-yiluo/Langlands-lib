# Unitriangular matrices as products of root elements with restricted entries

Let \(R\) be a commutative ring, \(J\subseteq R\) an additive subgroup and \(S\) a submonoid of
\(\mathrm{SL}_m(R)\). Write \(x_{ij}(t)=1+tE_{ij}\) for the root element of the root \((i,j)\).

`upperUnitriangular_mem_of_roots` states: if \(S\) contains \(x_{ij}(t)\) for every \(i<j\) and
every \(t\in J\), then \(S\) contains every upper unitriangular matrix \(b\) of determinant one
whose entries above the diagonal lie in \(J\). The proof is induction on the number of nonzero
entries above the diagonal. If there is one, choose a nonzero entry \((i,k)\) above the
diagonal whose column \(k\) is as large as possible. Then row \(k\) has no nonzero entry to the
right of the diagonal, so multiplying on the left by \(x_{ik}(-b_{ik})\) clears the entry
\((i,k)\) and changes no other entry (private lemma `transvection_mul_apply_clear`). The
product has one nonzero entry fewer above the diagonal and its entries still lie in \(J\), so
it lies in \(S\) by induction, and
\(b=x_{ik}(b_{ik})\cdot\bigl(x_{ik}(-b_{ik})\,b\bigr)\in S\).

`transpose_transvection` records that the transpose of \(x_{ij}(t)\) is \(x_{ji}(t)\).
`lowerUnitriangular_mem_of_roots` is the lower triangular version: a submonoid containing
\(x_{ij}(t)\) for every \(i>j\) and \(t\in J\) contains every lower unitriangular matrix of
determinant one with entries below the diagonal in \(J\). It is obtained by applying the upper
statement to the submonoid of matrices whose transposes lie in \(S\).

The modules `IntegralUnitriangular` and `LiftedIwahori` apply these statements with \(J\) a
subring above the diagonal and an ideal of it below the diagonal.
