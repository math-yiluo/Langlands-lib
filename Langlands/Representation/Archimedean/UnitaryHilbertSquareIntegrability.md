# Square-integrability of Hilbert-space matrix coefficients

Let a topological group \(G\) act unitarily and topologically irreducibly on a
complex Hilbert space \(E\). Write \(c_{x,y}(g)=\langle x,\pi(g)y\rangle\),
with the inner product linear in \(y\).

`coefficientL2Graph` is the submodule of the Hilbert direct sum
\(E\oplus L^2(\mu)\) consisting of \((y,f)\) with \(f=c_{x,y}\)
almost everywhere for a fixed \(x\).

`memLp_two_coefficient_right_of_one` uses a right-invariant Borel measure
\(\mu\) on \(G\). For a fixed left vector \(x\), if \(c_{x,y}\) belongs to
\(L^2(\mu)\) for some nonzero \(y\), then \(c_{x,v}\) belongs to \(L^2(\mu)\)
for every \(v\in E\). The proof takes the graph of
\(y\mapsto c_{x,y}\) in the Hilbert direct sum \(E\oplus L^2(\mu)\).
The graph is closed because an \(L^2\)-convergent sequence has an
almost-everywhere convergent subsequence, and \(c_{x,y}(g)\) is continuous
in \(y\) at each \(g\). The graph is invariant under the product of \(\pi\)
and right translation. Compressing the orthogonal projection onto the graph
to \(E\) gives a bounded operator in the commutant. The unitary Schur lemma
makes this operator a scalar. Its scalar is nonzero because the graph has a
vector with nonzero first coordinate. Applying the graph projection to
\((c^{-1}v,0)\), where \(c\) is the scalar, gives a graph vector with first
coordinate \(v\).

`memLp_two_coefficients_of_one` also assumes joint continuity of the action
and inversion invariance of \(\mu\). For nonzero
\(x,y\), square-integrability of \(c_{x,y}\) then gives square-integrability
of every \(c_{v,w}\). Unitarity gives
\(c_{y,x}(g)=\overline{c_{x,y}(g^{-1})}\). The proof applies the fixed-left
result, uses the inversion identity to exchange the two vectors, and applies
the fixed-left result again.
