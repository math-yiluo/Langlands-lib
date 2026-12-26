# Uniform simple intersection on diagonal charts

Write the chart equations as $z_i^n=a_i+b_i t^n$, with $c$ root coordinates, and put $B=\prod_i z_i$. Use the polynomial direction $v$ of `DiagonalDirection`. The condition `Simple` on a polynomial $p$ requires that at each zero of $p$ on the chart where $t\ne 0$, both $B$ and $D_v p$ are nonzero. It tests points in extensions of the coefficient field in the specified universe.

Fix $n>0$, $c$, a finite parameter type and a degree bound $d$. `exists_simple` gives a threshold for the size of a finite field $k$. For any larger $k$ and finite extension $K/k$, suppose all $b_i$ are nonzero. Take a polynomial affine family $A$ over $K$ whose base and coefficients have degrees at most $d$. Assume the rows of its coefficient matrix are independent at chart points where $t\ne 0$, tested in extension towers in the parameter universe. Given a squarefree polynomial $f$ over $k$ of degree at most $d$ in the output coordinates, double the columns of $A$ by adjoining their multiples by $t$. There are values in $k$ for both sets of parameters such that $f$ evaluated on this specialized family satisfies `Simple`.

Indeed, use `PolynomialJet.exists_transverse_equiv` with root labels modeled on $\operatorname{Fin}(c)$, adding one coordinate for $t$. The jet, equations, open condition, branch polynomial and $f$ have a common degree bound

$$
d+1+(n+nc)+1.
$$

This follows from the bounds on doubling, the direction and the jet, using $c\le nc$. The rank hypothesis follows from `DiagonalChart.fullRank`, and finite fields are perfect. In the resulting transversality conclusion the chart polynomials are unaffected by the extra parameter variables. The value and direction identities of `AffineSpecialization` then give the two required nonvanishing conditions on the specialized polynomial.
