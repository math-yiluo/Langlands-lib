# One exceptional layer of an exterior module

Write \(A=\Lambda_F V\) for the exterior algebra of a finite-dimensional
vector space over a field. Let \(M\) be a free left \(A\)-module,
finite-dimensional over \(F\) with compatible scalar actions. Consider
an increasing filtration by \(A\)-submodules \(L_j\), indexed by the
integers, with \(L_l=0\) and \(L_u=M\). Put
\[
 Q_j=L_{j+1}/L_j.
\]
In Lean the denominator is the inverse image of \(L_j\) under the
inclusion of \(L_{j+1}\) in \(M\).

`Langlands.Algebra.ExteriorFiltrationStatement` says that if \(l\le k<u\)
and each \(Q_j\) for \(l\le j<u\), \(j\ne k\), is free over \(A\), then
\(Q_k\) is free. So is every \(A\)-module \(N\) with \(A\)-linear maps
\(s:N\to Q_k\) and \(p:Q_k\to N\) satisfying \(ps=1_N\). This includes
the inclusion and projection of any one summand. The exceptional layer
may be the first or last layer.

This isolates the filtration argument on printed pp. 131–132 of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, following Proposition
7.7.4. There the support being studied contributes in just one
filtration degree. In that degree it suffices to recover the summand
of interest even if terms from larger supports also occur. The
statement takes the filtration, freeness of the total module, and
freeness in the other degrees as hypotheses. Constructing them from
the spectral sequence is a separate geometric step.
