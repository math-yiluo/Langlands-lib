# A finite formula at a prescribed level

Fix a level \(d\ge3\) with a nonzero principal average in an irreducible
admissible representation. Let \(Q_x\) denote the corresponding block from
[Vertices](Vertices.md). If two Cartan entries of a vertex representative
differ by more than \(nr\), there is an adjacent drop larger than \(r\).
Increasing the entries on the lower side by one strictly decreases energy.
The resulting earlier neighbour allows insertion of its level-\(d\) average
between the average at \(x\) and the base average of level \(r\), by the
threshold factorization. Hence \(Q_x e_{K_r}=0\).

The normalization of determinant degree then forces every contributing
coordinate into \([-nr,nr]\). There are \((2nr+1)^n\) possible vectors in
this box, and the vertices of each type form a finite set by compactness.
`ball` takes their union. For a test \(f\) invariant under left translation
by \(K_r\), the integrated action has image fixed by that group. Applying
`Splitting.trace_formula` and separation by conjugates of the fixed nonzero
average gives `finite_trace` for any endomorphism \(A\),
\[
 \operatorname{tr}(\rho(f)A)=
 \sum_{x\in\mathrm{ball}(nr)}\int f(g)\operatorname{tr}(Q_x\rho(g)A)\,d\mu(g).
\]
The count of vectors bounds the number of types. The total volume within
a type is estimated separately in [Packing](Packing.md).

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
