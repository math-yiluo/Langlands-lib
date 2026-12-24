# Polynomial families of first jets

A `PolynomialJet` consists of polynomial coordinates $x_i$ and $v_i$
over a field $K$. These record values and velocities. The interpretation
as velocities is supplied by an application. For $f$ over a subfield $k$,
`direction` forms the polynomial
$$
  \sum_i (\partial_i f)(x)v_i.
$$
In a tower $k\to K\to\Omega$, evaluating the substituted equation and
this polynomial gives the value and the directional derivative of $f$
at the evaluated tuple. The proof compares algebra homomorphisms on the
variables and then distributes evaluation over the sum.

When all coordinates of the jet have degree at most $d$, the substituted
polynomial has total degree at most $d\deg f$ and the direction has total
degree at most $d\deg f+d$. The substitution estimate follows by expanding
in monomials and summing the degrees of the substituted powers in each
product. A partial derivative of a monomial can only reduce its exponent
vector, giving the required weak degree bound for each partial.

Assume $K/k$ is algebraic and the parameter tuple $Y$ is a transcendence
basis of $\Omega/K$. It remains a transcendence basis over $k$.
`avoids_fixed` shows that a nonzero $f$ cannot vanish if the evaluated
values have a `GenericAffine` presentation in $Y$ with coefficients
algebraic over $k$. This uses injectivity of evaluation at independent
coordinates. If the velocities together with the values have such a
presentation with coefficients algebraic over $k[t]$ for one $t$ in
$\Omega$, `GenericAffine.moving` gives independence after at most one
deletion. Over a perfect $k$ of prime characteristic, `simple_moving`
then applies `IndependentComplement.simple` to show that whenever a
squarefree $f$ vanishes, its evaluated direction is nonzero. The two
cases allow separate treatment of branch points and varying ordinary
points in a polynomial family on a curve.
