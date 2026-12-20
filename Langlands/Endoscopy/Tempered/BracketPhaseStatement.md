# Conjugation phases from a self-dual bracket lattice

`Langlands.Endoscopy.Tempered.BracketPhaseStatement` isolates the algebra
behind S. Varma, *On a result of Mœglin and Waldspurger in residual
characteristic 2*, Lemma 5, especially equations (11), (13) and (14)
and part (d), PDF pp. 8–10. It applies to a fixed chart with explicit
first-order estimates. In the regular case the last conclusion is useful
for the support calculation in Lemma 9(a), PDF pp. 15 and 20.

Write \(e\) for the chart, \(L\) for the test lattice, \(M\) for a
compact lattice containing halves of elements of \(L\), and \(b\) for a
skew biadditive bracket. Write \(C=(K,\eta,f)\) for a compact type.
After conjugation by \(a\), the image of \(L\) is \(K\).
The character \(\alpha\) takes values in \(\mathbb C^\times\) and uses
the sign of \(\eta^{-1}\). In the regular orbit calculation it is
\(x\mapsto\psi(\beta(-t^{-2}Y,x))\).

`BracketChart` requires
\[
 \{m\mid \alpha(b(m,x))=1\ \text{for every }x\in L\}=L+Z .
\]
Here \(Z\) models the radical. Agreement of \(\eta^{-1}\) with \(\alpha\)
in the conjugated chart is required only on \(L\cap(2L+Z)\).
For \(m\in M,x\in L\), write
\[
 e(y)=e(m)e(x)e(m)^{-1},\qquad e(v)=e(y)e(x)^{-1}.
\]
The hypotheses supply \(y,v\in L\) with \(v\in 2L+Z\) and with
\(y-b(m,x)-x\) and \(v-b(m,x)\) in a subgroup \(J\) killed by \(\alpha\).
They also require \(e(-m)=e(m)^{-1}\).

The first conclusion is `CommonPhase` for \(g\mapsto f(aga^{-1})\)
and \(x\mapsto\mu(K)^{-1}\alpha(x)\). The two tests use the same
normalization here. Application to a Lie algebra Haar measure requires
the volume comparison separately. The second conclusion identifies
intertwining by \(ae(m)a^{-1}\) for \(m\in M\) with membership of \(m\)
in \(L+Z\). In particular, if an additive map preserves \(L\), kills
\(Z\) and fixes \(m\), then such an intertwiner belongs to \(K\).

This criterion leaves the construction of the chart and compact type,
the self-duality calculation and the two error bounds as hypotheses.
It does not require multiplication by two to preserve \(L\) surjectively.
