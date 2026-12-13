# Congruence estimates for neighbouring lattices

Let \(v\) be the multiplicative valuation and \(\pi\) a uniformizer.
`Level r` bounds all matrix entries by \(v(\pi)^r\), and `At r` applies
that bound to the difference from the identity. Matrix multiplication adds
levels. Conjugation by a diagonal power matrix \(t_a\) shifts the threshold
for the entry \((i,j)\) by \(a_i-a_j\).

For \(a_i\in\{0,1\}\), `threshold_factorization` splits an element of
\(t_a K_r t_a^{-1}\) into elements of \(K_r\) and \(t_b K_s t_b^{-1}\)
when \(r\ge2\) and \(s+b_i-b_j\le r-1\) wherever \(a_i<a_j\). Here \(K_r\)
denotes the principal subgroup in positive level. The entries of \(g-1\)
with \(a_i<a_j\) form a square-zero matrix \(N\). Take the second factor
to be \(1+N\). The correction term in \(g(1-N)\) has level at least
\(2(r-1)\ge r\).

`principal_basis` uses the matrix congruence neighbourhood basis. Integral
changes of basis preserve the groups. Changing the lattice by one step costs
at most one level. A commutator of two elements of \(K_r\) belongs to
\(K_{2r}\), so \(K_r\) normalizes any intermediate subgroup between
\(K_s\) and \(K_r\) when \(s\le 2r\). These estimates give the subgroup
inclusions and commutations used in [Vertices](Vertices.md).

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
