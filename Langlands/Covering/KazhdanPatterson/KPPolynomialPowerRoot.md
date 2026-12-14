# Polynomial roots of semisimple powers

For an element $y$ of an algebra over a field $F$, `kpPolynomialRoots F n y` consists of its $n$th roots in $F[y]$. If $x$ is an endomorphism of a finite-dimensional $F$-space of dimension at most $r$ and $y=x^n$ is semisimple, `kpPolynomialRoots_nonempty` shows that this set is nonempty under `KPMezoAssumptionOne n r c`. Only the coprimality of $n$ with integers from $2$ through $r$ is used. A polynomial root commutes with the entire centralizer of $y$, which is useful when comparing centralizers at singular powers.

## Proof

The algebraic input `kpPowerDescent` extends the field norm argument of `Global.Arithmetic.PowerDescent.exists_pow_eq_of_coprime_degree` to a reduced finite-dimensional commutative algebra $A$ embedded in a commutative algebra $B$ of dimension at most $r$ over $F$. For each maximal ideal of $A$, choose a maximal ideal of $B$ above it by integrality. The induced extension of residue fields has degree at most the dimension of $B$, by the tower law and surjectivity of the quotient map. An $n$th root in $B$ therefore descends in each residue field by coprimality. Use `IsArtinianRing.equivPi` to assemble these roots into a root in $A$.

Apply the result inside $B=F[x]$ with $A=F[x^n]$. The power basis and Cayley–Hamilton bound the dimension of $B$ by that of the original space. Every polynomial in $x^n$ acts semisimply, hence every nilpotent in $A$ is zero. This supplies reducedness. The resulting root maps to the required polynomial in the endomorphism algebra.
