# Descent on a compact shell

`Langlands.Endoscopy.Tempered.ShellDescentStatement` is a sufficient
condition for `LocalHoweBounds`, used in the character expansion criterion
`LocalHoweStatement` for AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Appendix D.4, pp. 188–189. The construction
adapts the decreasing averages argument of
`Langlands.HarmonicAnalysis.UnitConjugation.HoweFiniteness` to sequences
with only eventual invariance on bounded sets of acting elements. The
ambient space only needs its additive structure and scalar dilations.

Let \(Y\) be a finite-dimensional vector space over a nonarchimedean
local field \(F\) with the module topology, and let a topological group
\(G\) act on \(Y\) continuously. Take \(p\in F^\times\) with \(p^h\to0\),
a closed set \(N\subset Y\), a compact open neighborhood \(A\) of zero and
a compact open additive subgroup \(L\). Write \(b_{x,M}\) for the
characteristic test of \(x+M\). Consider a sequence \(R_n\) of distributions
on \(Y\). Assume `LatticeInvariance G R`, meaning eventual invariance
uniformly on each compact set of elements of \(G\) and at each fixed
compact open translation level. The other hypotheses are as follows.

* `ConicVanishing p N R` requires that for each compact \(C\) disjoint
  from \(N\) and compact open additive subgroup \(M\), eventually in \(n\)
  one has \(R_n(b_{x,M})=0\) for **all** \(h\ge0\) and \(x\) such that
  \(p^h(x+M)\subset C\).
* `ShellAverages G p N A L ho hc` concerns each point of \(N\) in the
  shell \(A\setminus pA\). Near such a point choose a neighborhood \(V\),
  a compact \(K\subset G\) and a compact open additive subgroup \(M\).
  For all large \(h\) and \(x\) with \(p^{h+1}x\in V\), there must be
  an \(L\)-invariant test \(f\) supported in \(p^{-h}A\) such that
  \(T(f)=T(b_{x,L})\) for every distribution \(T\) invariant under
  pullback by elements of \(K\) on \(M\)-invariant tests.

Then `LocalHoweBounds N R` holds. In particular \(R_n\) eventually
kills each test zero on \(N\) and the restrictions to tests invariant
by \(L\) eventually lie in one finite-dimensional space. The assertion
also covers an empty intersection of the shell with \(N\).
