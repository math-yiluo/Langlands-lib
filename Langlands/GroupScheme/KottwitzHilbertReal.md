# The relative sign at a real place

`KottwitzHilbert.real_relative` evaluates the relative sign on two diagonals
with $p$ and $q$ positive entries at a given real place. A nonzero entry
is negated and a zero entry is replaced by $1$. Thus a pair of coefficients
contributes $-1$ exactly when both original entries were positive, by
`KTheory.coe_infiniteHilbertSymbol_of_isReal`.

On a set of $p$ positive entries, the product over $i<j$ is
$(-1)^{\binom p2}$. The proof inducts by adjoining a new greatest element,
which contributes one pair for each old element. The cross pairs and the
repeated pairs contribute $(-1)^{pq}$ and $(-1)^q$. The total exponent is

$$
E=\binom p2+\binom q2+pq+q.
$$

For $d=p-q$, doubling gives $2E=d(d-1)+4pq$. Writing $d$ as either $2k$
or $2k+1$ with $k=\lfloor d/2\rfloor$ proves that $E$ has the parity of
$k$. Reduction of the powers modulo two proves the formula, including for
negative $d$. This is the arithmetic calculation behind the use of the
positive Killing indices in `kottwitzRealSign_eq_relative`.
