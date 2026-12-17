# Comparison with represented finite type lattice quotients

`FiniteQuotientComparisonStatement` states Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Corollary 8.1.14, pp. 140–141, for the
scheme actions of Hypothesis 8.1.9, p. 138. It extends the conclusion
to all positive degrees and the coefficients to any field \(K\) of
characteristic zero.

Consider two actions \(G\curvearrowright X\) and
\(G'\curvearrowright X'\) over a finite field \(k\). All four schemes
are locally of finite type. For each action assume that the group is
commutative, its geometric component group is finitely generated, and
the geometric stabilizers are quasi-compact.
`HasFiniteTypeLatticeQuotients` requires a discrete torsion-free subgroup
with represented finite type fppf quotients of both the group and the
scheme. The quotient scheme may be nonseparated.

For the first action write \(\sigma\) for geometric Frobenius and \(c\)
for projection to components. Fix a \(\sigma\)-invariant character
\(\chi:G(\bar k)\to K^\times\) of finite order. In degree \(n>0\), put
\[
 A_n=|(\ker c)^{\sigma^n}|
 \sum_{[(x,p)]}\frac{\chi(p)}{|\operatorname{Aut}(x,p)|},
 \qquad p\sigma^n x=x.
\]
This is `degreeMass`. Define \(A'_n\) likewise for the second action
and its own invariant character of finite order. The assertion includes
finiteness of both twist groupoids in each positive degree. If
\(A_n=A'_n\) for all positive \(n\) above some bound, then equality
holds for every positive \(n\), including \(n=1\).

The generality comes from the fixed point congruence argument of
`LatticeComparisonProof`. Refinement inside each character kernel
reduces the masses to fixed finite linear combinations of twisted
counts on finite type quotients. For a given \(n\), the counts in
degrees \(n\) and \(np\) agree modulo \(p\) for arbitrarily large
primes \(p\) in a suitable progression. Applying a rational linear
functional and clearing denominators then detects any nonzero
difference in degree \(n\). These steps use characteristic zero and
work for finite type quotient schemes without a separation hypothesis.
