# Equal-degree forms over a rational function field

For a coefficient array indexed by maps from a finite set $I$ to a
finite set $S$, `tensorForm` evaluates
$$
 F_c(x)=\sum_{f:I\to S} c_f \prod_{i\in I} x_{f(i)} .
$$
This is the diagonal of a multilinear form. The indexing keeps track of
the order of the factors when expanding a product of linear forms, as in
the Galois formula for a norm. It requires no division by factorials.

Let $k$ be algebraically closed and let $e=|I|>0$. Consider $r$ such
forms in $s=|S|$ variables with coefficients in $k[X]$ of degree at most
$d$. `polynomial_zero` gives a nonzero common solution with polynomial
coordinates of degree at most $n$ provided
$$
 r(d+en+1)<s(n+1).
$$
Indeed `degree_bound` bounds the degree of each substituted form by
$d+en$. Substitute polynomials of degree at most $n$ with independent
indeterminates as coefficients. Taking the coefficient of each power
from $0$ to $d+en$ gives equations over $k$ in $s(n+1)$ variables.
Specializing the indeterminates commutes with extracting coefficients
by `coeff_substitute`. The equations vanish at zero because $I$ is
nonempty. `exists_nonzero_common_zero` supplies a nonzero tuple of
coefficients. The degree bound for the specialization ensures that the
remaining coefficients vanish too.

For coefficients in $k(X)$, `rational_zero` assumes $re<s$. Clear one
common denominator and choose $d$ bounding all numerator degrees. With
$n=r(d+1)$ the left side of the displayed inequality is $(re+1)n$,
at most $sn$ and strictly less than $s(n+1)$. Apply the polynomial
result, embed the coordinates in the fraction field, and cancel the
nonzero denominator.
