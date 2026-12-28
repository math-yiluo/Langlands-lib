# Local splitting near a regular diagonal matrix

A bracket computation via the matrix Lie equivalence shows that a point belongs
to the Lie centralizer of $D(p,s)=\operatorname{diag}(p,s)$ for $p\ne s$ exactly
when its off-diagonal entries vanish. The module also records how conjugation
transports equal stabilizers and how to compose such identifications. In
`not_regular_scalar`, two noncommuting elements of the full stabilizer rule out
regularity of a scalar matrix.

Two conjugate diagonal matrices have identical trace and determinant. `eigen_eq`
uses these identities to recover the entries up to permutation. Conversely, a
matrix with trace $p+s$ and determinant $ps$ for $p\ne s$ has the same separable
characteristic polynomial as $D(p,s)$. `exists_smul_diag` applies rational
conjugacy for matrices with the same separable characteristic polynomial.

For a matrix $Y$, put $m=\operatorname{tr}(Y)/2$ and
$\Delta=m^2-\det Y$. At $D(c,d)$ with $c\ne d$ we have
$\Delta=((c-d)/2)^2$. The squaring map $F^\times\to F$ is open by openness
of powers on the units of a characteristic-zero local field and openness of the
inclusion into $F$. This argument also applies in residue characteristic two.

Given a neighborhood $A$ of $(c,d)$, take the image of
$\{(m,u)\in F\times F^\times:(m+u,m-u)\in A\}$ under $(m,u)\mapsto(m,u^2)$.
This is a neighborhood of the parameters of $D(c,d)$. The parameter map is
continuous. Each matrix sufficiently near $D(c,d)$ consequently has the same
trace and determinant as some $D(m+u,m-u)$ with distinct entries in the prescribed
neighborhood. Conjugacy gives `eventually_split`.
