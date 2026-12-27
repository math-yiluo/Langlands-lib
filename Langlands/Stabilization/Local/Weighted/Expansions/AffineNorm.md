# Affine representability of the norm equations

This is the affine construction behind the fibre products in
Mœglin–Waldspurger, volume I, III.2.2 (2)–(3), pp. 323–324. Work over a
field $K$. For a finite set $I$ and a positive integer $N$ write
$M=(\mathbb Z/N)^I$. Let $J$ be a finite set and take finite extensions
$E_{jm}$ of $K$ inside its algebraic closure.

Let $T$ be a functor on commutative $K$-algebras with values in abelian
groups. Its underlying set functor is corepresented by an algebra $B$.
Take a natural homomorphism $i_R:T(R)\to(R^\times)^I$. Use the equations
`NormRows.Points` with the rows `monomials` of `NormCoordinates`. Thus the
variables are $t\in T(R)$, vectors $x_j\in(R^\times)^I$, and tensor units
$y_{jm}\in(E_{jm}\otimes_K R)^\times$. The product of the $x_j$ is $i_R(t)$,
and each monomial in $x_j$ is the corresponding determinant norm of $y_{jm}$.

`AffineNormStatement` asserts that there is one commutative $K$-algebra
$D$ with equivalences from $\operatorname{Hom}_{K\text{-alg}}(D,R)$ to
these solution sets. For a coefficient map $f:R\to S$, postcomposition
corresponds to $T(f)$ on $t$, the unit map of $f$ on the entries of $x_j$,
and the unit map of $1\otimes f$ on $y_{jm}$. This is representability by
an affine scheme in the language of its functor on algebras. The assertion
does not require a splitting of the input group and makes no smoothness
claim for arbitrary $T$.
