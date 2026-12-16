# Roots of unity in a primary matrix algebra

For an invertible matrix $x$ over $F$, `KPPrimary x` means that every
matrix in $F[x]$ is either invertible or nilpotent. This criterion is
useful when counting roots over conjugacy classes because it passes to
polynomials in $x$. It also passes to conjugates by transport of the
algebra, and in particular applies to all powers and invertible scalar
multiples of $x$.

`KPPrimary.of_dvd_pow` gives the criterion whenever the characteristic
polynomial divides a power of an irreducible $p$. Indeed, Cayley–Hamilton
gives $p(x)^k=0$ for such an exponent $k$. If $p$ divides $q$, then
$q(x)^k=0$. Otherwise a Bézout identity for $p^k$ and $q$ exhibits an
inverse to $q(x)$. This allows nontrivial Jordan blocks.

## Torsion and polynomial roots

Suppose $F$ has characteristic zero and contains a primitive $n$-th root
of unity, $n>0$, and the matrix size is positive. If $x$ is primary and
$z$ in $F[x]$ satisfies $z^n=1$, `KPPrimary.exists_scalar` shows that $z$
is a scalar root of unity. To see this, write $A=F[x]$. An ambient unit
in $A$ is a non-zero-divisor in $A$, hence a unit there by Artinianity.
Reduce $z$ at a maximal ideal of $A$. In the residue field its image is
a power of the chosen primitive root, hence comes from a scalar $b$ with
$b^n=1$. So $z-b$ is a nonunit and thus nilpotent. Uniqueness of the lift
of a simple root through nilpotents applied to $X^n-1$ gives $z=b$.

If $y^n=x^n$ and $y$ is polynomial in $x^n$, then $y$ and its inverse
lie in $F[x]$. Applying the torsion result to $xy^{-1}$ gives
`KPPrimary.scalar_mul_of_polynomial`. This argument isolates the roots
needed when restricting the power map to matrices of primary type.
