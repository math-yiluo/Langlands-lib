# Common powers for the signed centralizer

For an involution $\sigma$ on a finite extension $E/F$ in characteristic
zero, let $S$ be its signed adjoint on matrices of size $n+1$.
`SignedPowersStatement` asserts the existence of a list of nonzero scalars
$u_j$ in $E$ and integers $0\le k_j\le n$, chosen independently of the
skew matrix $X$. Every $u_j X^{k_j}$ is skew. When $X^{n+1}=0$ and
$X^n\ne 0$, these weighted powers are linearly independent over $F$ and
span the skew matrices commuting with $X$.

This is a derived basis criterion for applying trace-power invariants to
signed orbits. The centralizer of a single nilpotent string consists of
polynomials in the string. Subtracting the signed adjoint of each monomial
produces weighted powers, and these span the skew part since two is
invertible. One may select a basis at the shift and carry the same list to
every full string by conjugacy. The formulation accommodates both the
identity involution and a nontrivial involution. It makes no assumption
that the fixed field is exactly $F$.
