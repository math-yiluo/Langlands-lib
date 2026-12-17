# Weighted trace for a separated lattice quotient

`LatticeTraceStatement` formulates the counting identity of Ngô, *Le
lemme fondamental pour les algèbres de Lie*, Hypothesis 8.1.9 and
Proposition 8.1.13, pp. 138–140, in the case of a separated scheme
quotient. The separatedness of the orbit quotient is explicit here
because the compact support construction uses it. The statement
concerns one choice of lattice. The comparison of graded spaces
under refinement is a separate assertion.

Let \(G\) act on \(X\) over a finite field \(k\). Both are locally
of finite type, \(G\) is commutative with finitely generated geometric
component group, and the geometric stabilizers are quasi-compact.
Suppose a discrete torsion-free subgroup \(L\) gives represented fppf
quotients \(q:G\to Q\) and \(\pi:X\to Y\), with \(Q,Y\) of finite
type and \(Y\) separated. Write \(P=G(\bar k)\), \(c,d\) for the
component maps of \(G,Q\), and \(\sigma\) for geometric Frobenius.

The statement gives the descended action of \(Q\) on \(Y\) and
finiteness of the groupoid of pairs \((x,p)\) with \(p\sigma x=x\).
`cl` assigns to each pair the class of \(p\) in the torsion subgroup
\(T\) of \(P_\sigma=P/\{h(\sigma h)^{-1}\}\). This is the description
of continuous \(H^1\) by geometric Frobenius evaluation.

Take a prime \(\ell\) invertible in \(k\), a field isomorphism
\(e:\overline{\mathbf Q}_\ell\simeq K\), a character
\(\kappa:T\to K^\times\), and any extension \(\chi:P_\sigma\to K^\times\)
whose pullback to \(L(\bar k)\) is trivial. `IsDescendedCharacter`
specifies an invariant character \(\xi\) on the components of \(Q\)
by \(e(\xi(d(q(p))))=\chi([p])\) for every \(p\in P\).
The statement gives this character and asserts
\[
 |(\ker c)^\sigma|
 \sum_{[(x,p)]}\frac{\kappa(\mathrm{cl}(x,p))}{|\operatorname{Aut}(x,p)|}
 =
 e\left(\sum_i(-1)^i\operatorname{Tr}\left(
 \sigma\mid H^i_c(Y_{\bar k},\overline{\mathbf Q}_\ell)_{\xi\circ d}
 \right)\right).
\]
One can take \(e\) to be the identity or use a specified comparison
with complex coefficients. No topological compatibility is involved.

The reduction uses Lang surjectivity on the neutral group. It makes
the pullback of \(\chi\) trivial there, so the character factors
through the finite component quotient described in `LatticeGroup`.
In particular it has finite order. The neutral groups of \(G,Q\)
are isomorphic and their rational orders equal the prefactor.
The equivalence in `LatticeActionStatement` sends a twist \(p\)
to \(q(p)\), preserving its weight after applying \(e\). The
finite type formula in `SchemeTraceStatement` and compatibility of
weighted cardinality with field maps give the indicated identity.
This module states the result without proving it.
