# A lifted Iwahori-type subgroup

**Level data.** `IwahoriLevel F` records a subring \(O\subseteq F\), an ideal
\(\mathfrak a\subseteq O\) and a subgroup \(V\) of units of \(O\) such that \(1+x\in V\) for every
\(x\in\mathfrak a\). `P.lower n` is the group of lower unitriangular matrices with entries in
\(\mathfrak a\) below the diagonal and `P.upper n` the group of upper unitriangular matrices in
\(\mathrm{SL}_n(O)\) (module `IntegralUnitriangular`). For the valuation ring of a local field,
its maximal ideal and its unit group, the products \(L\,T\,U\) of these groups with the
diagonal matrices in \(V\) form the Iwahori subgroup of \(\mathrm{SL}_n(O)\).

**Setting.** \(q\colon W\to\mathrm{SL}_{r+1}(F)\) is a surjective homomorphism whose kernel is
central and killed by a natural number \(e\) with \(e\neq0\) in \(F\). Two hypotheses on the
canonical coroot lifts \(h_{ij}\) and their defects \(d_{ij}\) (module `IntegralTorusLift`) are
used:

- `hV`: \(d_{ij}(x,y)=1\) for all roots and \(x,y\in V\) (`HasTrivialCorootDefectsOn`);
- `hD`: \(d_{k,k+1}(u,b)=1\) for every simple root, every \(u\in V\) with
  \(u-1\in\mathfrak a\) and every \(b\in F^\times\).

**Lifts of the three factors.** `iwahoriLowerLift` and `iwahoriUpperLift` restrict the canonical
lower and upper unipotent lifts \(s^\mp\) (module `LowerUnipotentLift`); on root elements they
are the canonical root lifts (`iwahoriLowerLift_transvection`,
`iwahoriUpperLift_transvection`). The diagonal part is `integralTorusLift`, written \(T\).
`IsIwahoriProduct w` says \(w=s^-(a)\,T(\tau)\,s^+(b)\) with \(a\in L\), \(\tau\in V^r\) and
\(b\in U\).

**Closure under multiplication.** `iwahoriStabilizer` is the submonoid of \(g\in W\) such that
left multiplication by \(g\) preserves the Iwahori products.

- Lower lifts and lifted torus elements belong to it (`iwahoriLowerLift_mem_stabilizer`,
  `integralTorusLift_mem_stabilizer`): a torus element moves past \(s^-(a)\) with the
  conjugated lower matrix, by the equivariance of \(s^-\) and integrality of the diagonal
  entries.
- `simpleRoot_mem_stabilizer`: the lift \(x(v)\) of a simple root element
  \(1+vE_{k,k+1}\) with \(v\in O\) belongs to it. Write \(c\) for the entry \((k+1,k)\) of \(a\)
  and split \(a=a'\,y(c)\) with the entry \((k+1,k)\) of \(a'\) zero. Conjugation by
  \(1+vE_{k,k+1}\) keeps \(a'\) in \(L\) (`transvection_conj_mem_lowerUnitriangularIn`), so
  \(x(v)\,s^-(a')=s^-(a'')\,x(v)\). If \(c=0\) the root lift moves past the torus element into
  the upper factor (`transvectionPowerLift_mul_torus_upper`). Otherwise \(u=1+cv\in V\) with
  \(u-1\in\mathfrak a\), and the exchange formula `transvectionPowerLift_swap` (module
  `RootLiftSwap`) gives \(x(v)\,y(c)=y(c/u)\,h_{k,k+1}(u)\,x(v/u)\), the defect vanishing by
  `hD`. Here \(c/u\in\mathfrak a\), \(v/u\in O\) and \(h_{k,k+1}(u)\) is a lifted torus element.
- `iwahoriUpperLift_mem_stabilizer`: every \(s^+(b)\), \(b\in U\), belongs to it. By
  `upperUnitriangular_mem_of_roots` it suffices to treat root elements \(1+vE_{ij}\) with
  \(i<j\) and \(v\in O\). This is induction on \(j-i\): simple roots are the previous item, and
  otherwise the commutator formula
  \([1+vE_{i,i+1},\,1+E_{i+1,j}]=1+vE_{ij}\) (`transvection_commutator_consecutive`)
  writes the root element as a product of root elements of smaller height.

`liftedIwahori` is the set of Iwahori products. It is a subgroup: closed under multiplication
by the stabilizer statements, and under inversion because
\((s^-(a)T(\tau)s^+(b))^{-1}=s^+(b^{-1})T(\tau^{-1})s^-(a^{-1})\cdot1\) is obtained from the
identity by left multiplications with elements of the stabilizer.

**Injectivity.** `eq_one_of_mem_liftedIwahori`: an element of `liftedIwahori` with trivial
image is trivial. If \(a\,t\,b=1\) with \(a\) lower unitriangular, \(t\) diagonal and \(b\) upper
unitriangular, then \(tb=a^{-1}\) is both upper and lower triangular with unit diagonal; so
\(t=1\), \(b=1\), \(a=1\), and the torus parameters are trivial because the simple coroot
coordinates determine the diagonal matrix.
