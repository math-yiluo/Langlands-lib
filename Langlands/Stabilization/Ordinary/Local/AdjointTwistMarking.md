# Marking a maximal torus of an adjoint twist

`AdjointTwistMarkingStatement` gives a rational torus embedding on the
quasisplit side of a given inner chart. It also specifies the change of
cocycle and two normalizations.

Let \(F\) have characteristic zero, \(K=\bar F\), and
\(\Gamma=\operatorname{Gal}(K/F)\). Let \(q:G\to A\) be an adjoint
quotient with \(G\) quasisplit. Take a connected reductive group \(J/F\),
an isomorphism \(e:J_K\simeq G_K\) with Galois discrepancy given by a
locally constant cocycle \(b:\Gamma\to A(K)\) in the convention of
`IsAdjointTwist`, and a maximal torus \(k:T\to J\) over \(F\).

There exist \(x\in G(K)\), a locally constant cocycle \(c:\Gamma\to A(K)\)
and a maximal torus \(i:T\to G\) over \(F\). With \(a=q(x)\) and
\(l=\operatorname{Int}(x)\circ e\), one has
\[
 a b_\sigma=c_\sigma\sigma(a),\qquad l\circ k_K=i_K.
\]
The chart \(l\) exhibits \(J\) as the adjoint twist by \(c\). If some
\(y\in A(K)\) satisfies \(y b_\sigma=\sigma(y)\) for all \(\sigma\),
then \(c=1\). If \(b=1\) already, then \(x=1\), preserving the chart.

## Origin and use

In J. Arthur, *A stable trace formula III. Proof of the main theorems*,
§7, proof of Lemma 7.2, p. 99, the transfer of the torus to a quasisplit
Levi precedes the construction of (7.5). Here the transfer takes place in
the ambient quasisplit group. Conjugating the entire chart retains the
same source torus, so a cocharacter used to recover a Levi pair can be
transported through the resulting marking. The assertion concerns the
local algebraic data only and does not specify a target Levi in advance.

The transfer input is the inner form case of R. Kottwitz, *Rational
conjugacy classes in reductive groups*, Corollary 2.2, p. 788, as in
`Langlands.Stabilization.TwistedElliptic.QuasiSplitTorusTransferStatement`.
After lifting the discrepancies to \(G(K)\), transfer puts the new
discrepancies inside the image of the torus. They centralize that image,
so the restriction of the chart descends. The cocycle formula comes from
conjugation of the chart. For a coboundary one can take any lift of \(y\),
choosing the identity for the trivial cocycle.
