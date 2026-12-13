# Uniqueness of extension across the rank-one wall

On a product of an open set in a finite-dimensional real vector space with
an open set in the real line, let $q$ denote the last coordinate. Write
$R=4q\partial_q^2+2\partial_q$ on tests. Suppose $k$ is a nonzero real
number and $B$ is a continuous real linear test operator preserving supports
and commuting with multiplication by every power of $q$. This last pair of
properties defines `IsRankOneTangentialTestOperator`.

For any complex eigenvalue $e$, `eq_zero_of_rankOneWallEigen` shows that a
distribution $T$ supported on $q=0$ vanishes if

$$
T((kR+B)(qf))=eT(qf)
$$

for every test $f$. Consequently a solution on all tests equals any extension
of its restriction to $q\ne0$ satisfying the equation on these multiples
of $q$. The last theorem applies this to extensions by locally integrable
densities.

The proof uses the compact order bound from `FlatProductJets` separately on
the support of each test. On that compact set, $T$ kills all tests divisible
by $q^{m+1}$ for $m$ the compact order, by transverse jet vanishing. If $T$
kills all $q^{n+1}g$ with $g$ supported there, the equation on such tests
reduces by `rankOneRadialTransposeTest_power_succ` to
$k(n+1)(4n+2)T(q^ng)=0$. Every discarded term still has support in the
same compact set. Descending to zero proves vanishing without a uniform
order bound over the domain.
