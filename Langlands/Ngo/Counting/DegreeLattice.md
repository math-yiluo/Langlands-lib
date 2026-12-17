# Lattice quotients over varying finite extensions

`DegreeLatticeStatement` expresses the formula following Proposition
8.1.13 of Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 140,
in the geometric presentation of the quotient groupoid for schemes.

Let a commutative group scheme \(G\) with finitely generated geometric
component group act on \(X\) over a finite field \(k\). Both schemes
are locally of finite type and the geometric stabilizers are
quasi-compact. A discrete torsion-free subgroup \(L\) has represented
fppf quotients \(q:G\to Q\) and \(\pi:X\to Y\), with \(Q,Y\) of finite
type and \(Y\) separated. Let \(\ell\) be a prime invertible in \(k\).
The assertion gives a compatible action of \(Q\) on \(Y\) and finiteness
of the groupoids `DegreeTwists` of the original action for every \(n>0\).

Fix an isomorphism \(e:\overline{\mathbf Q}_\ell\simeq K\). Let
\(\chi:G(\bar k)\to K^\times\) be invariant under geometric Frobenius
\(\sigma\) and trivial on \(L(\bar k)\). The statement gives an invariant
character \(\xi\) on the geometric components of \(Q\) with
\(e(\xi([q(g)]))=\chi(g)\). If \(F_i\) denotes geometric Frobenius on
the simultaneous \(\xi\)-eigenspace for translation pullbacks in
\(H_c^i(Y_{\bar k},\overline{\mathbf Q}_\ell)\), then for every \(n>0\)
\[
 |G^0(k_n)|\sum_{[(x,p)]\,:\,p\sigma^n x=x}
 \frac{\chi(p)}{|\operatorname{Aut}(x,p)|}
   =e\left(\sum_i(-1)^i\operatorname{Tr}(F_i^n)\right).
\]
Here \(k_n\) has degree \(n\) over \(k\). `degreeMass` uses the order of
the neutral kernel fixed by \(\sigma^n\).

For the derivation, Lang surjectivity on \(G^0\) makes \(\chi\) trivial
there. The quotient component group is finite, so descent through \(q\)
also implies finite order. The neutral isomorphism in `LatticeGroupStatement`
preserves fixed orders. Equivariance of the two projections for Frobenius
persists for powers, so `FreeQuotientStatement` applies to each degree
with the same geometric kernel. The induced equivalence preserves weights
after coefficient transport. `DegreeSchemeStatement` on \(Y\) then
supplies the formula with a single family \(F_i\).
