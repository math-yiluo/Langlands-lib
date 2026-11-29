# Small sublevels of a polynomial over an ultrametric field

For a nonzero polynomial \(p\) of degree \(d\), suppose \(r>0\) and
\(\epsilon<|\operatorname{lc}(p)|r^d\). `polynomialSublevelCover` proves
that the set of \(x\) with \(|p(x)|\le\epsilon\) is covered by at most
\(d\) closed balls of radius \(r\).

If no such cover exists, choose \(d+1\) sublevel points successively,
each outside the radius-\(r\) balls centered at the preceding points.
Their pairwise distances exceed \(r\). The leading coefficient in the
Lagrange interpolation formula is a sum of the values of \(p\) at the
nodes divided by the products of the corresponding pairwise differences.
Each summand has norm at most \(\epsilon/r^d\). The ultrametric
inequality gives the same bound for the leading coefficient, a
contradiction.

The uniformity in all coefficients below the leading term gives an
elementary route to small-negative-power estimates for polynomial
weights on local-field coordinate spaces. Such estimates are used for
Cartan discriminants in Harish-Chandra, *Harmonic Analysis on Reductive
p-adic Groups* (1970), Part VII, Lemma 44, printed p. 89.
