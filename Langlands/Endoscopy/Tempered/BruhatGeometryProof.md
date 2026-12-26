# Deriving the ordered cells and stabilizer conditions

The theorem `bruhatGeometry` proves `BruhatGeometryStatement`. It uses
the action of \(P\times U\) on \(G\) given by \((p,u)x=pxu^{-1}\). The
orbits of this action are exactly the ranges of the multiplication maps
`Whittaker.cellMap P U x`, \((p,u)\mapsto pxu\), that appear in
`Whittaker.HasBruhatCells`.

## Finitely many cells

If \(x=b_1nb_2\) with \(b_1,b_2\in B\) and \(n\in W\), write \(b_2=zu\)
with \(z\in Z\), \(u\in U\). Then
\[
x=b_1(nzn^{-1})\,n\,u\in PnU,
\]
because \(B\le P\) and \(nZn^{-1}\subseteq P\). Choosing a representative
in \(W\) for each \(B,B\) double coset therefore gives a surjection from
the finite set \(B\backslash G/B\) onto the orbit space of \(P\times U\).

## The ordering and the open orbit maps

The groups \(P\) and \(U\) are closed in \(G\), so they and \(P\times U\)
are locally compact and σ-compact, and the action is continuous. The
complement of the open orbit \(PwU\) is closed and invariant.
`Langlands.Topology.FiniteOrbitProof.exists_ordering_of_closed`, applied
to this complement, orders its orbits so that each initial union, joined
with \(PwU\), is open. Prepending \(w\) gives representatives with
\(r_0=w\), a disjoint cover of \(G\) by their orbits and open initial
unions; this includes the case where the complement is empty.

For each representative \(r_i\),
`Langlands.Topology.RenardOrbitQuotient.finiteOrbitsLocallyClosed`
(applied with `Langlands.Topology.isLocallyProfinite_of_mathlib`) shows
that the orbit of \(r_i\) is locally closed, hence locally compact.
The σ-compact group \(P\times U\) acts transitively on that orbit, so
Mathlib's `isOpenMap_smul_of_sigmaCompact` makes the orbit map
\((p,u)\mapsto pr_iu^{-1}\) open onto the orbit. Composing with the
homeomorphism \((p,u)\mapsto(p,u^{-1})\) gives the openness of the
corestricted multiplication map `Set.rangeFactorization (cellMap P U r_i)`.
This proves `HasBruhatCells D.P U w`, the first conjunct.

## The half modulus on stabilizers

Let \(p\in P\), \(u\in U\) with \(px=xu\). Since every compact subset of
\(U\) lies in a compact subgroup, choose a compact subgroup \(K\le U\)
containing \(u\). The subgroup \(J=P\cap xKx^{-1}\) of \(P\) is compact,
since \(P\) is closed and \(xKx^{-1}\) is compact, and it contains
\(p=xux^{-1}\). `HaarModulus.closedHalfCharacter_eq_one_of_mem_isCompact`
then gives `D.half p = 1`. This holds for every stabilizing pair, at
\(w\) and at every other point.

## The stabilizer conditions

At \(w\), the character condition \(\psi(q(p))=\chi(u)\) with
\(q(p)\in V\) and the surjectivity onto \(V\) are the hypotheses of the
statement; together with the half modulus they give the second and third
conditions of `Whittaker.HeredityGeometry`.

Let \(x\) lie outside the open cell \(PwU\). Its \(B,B\) double coset
has a representative \(n\in W\), and by the first step \(x=anb\) with
\(a\in P\), \(b\in U\). Then \(n\) is outside the open cell too, since
otherwise \(x\in PwU\). Take the given \(u\in U\) with \(\chi(u)\neq1\)
and \(nun^{-1}\in N\); then \(nun^{-1}\in P\). Put
\(t=a(nun^{-1})a^{-1}\in P\) and \(v=b^{-1}ub\in U\). Then \(tx=xv\), the
half modulus of \(t\) is \(1\) by the previous step, \(q(t)=1\) because
\(q(nun^{-1})=1\) for \(nun^{-1}\in N\), and
\(\chi(v)=\chi(u)\neq1\) because \(\chi\) takes values in the commutative
group \(\mathbb{C}^\times\). These are the remaining stabilizer
conditions.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
