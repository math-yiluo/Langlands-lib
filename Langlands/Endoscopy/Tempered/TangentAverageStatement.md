# Decreasing averages from first-order orbit directions

`Langlands.Endoscopy.Tempered.TangentAverageStatement` supplies the
`ShellAverages` hypothesis of `ShellDescentStatement`. This is a geometric
step toward the local character expansion used in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Appendix D.4, pp. 188–189. It isolates the role of infinitesimal
conjugations in the averaging argument of
`Langlands.HarmonicAnalysis.UnitConjugation.IdempotentGradingAverage`.

Let \(Y\) be a topological additive group and a vector space over a field
\(F\) with a topology making scalar multiplication continuous. A locally
compact topological group \(G\) acts continuously, additively and compatibly
with scalar multiplication on \(Y\). Fix a compact open additive subgroup
\(L\), a unit \(p\) of \(F\) with \(p^h\to0\), a subset \(N\) and an
open set \(A\) of \(Y\).

`OrbitDirection G p z u` means there are \(k_h\to1\) in \(G\) with
\[
  p^{-(h+1)}(k_h w-w)\longrightarrow u
     \qquad ((h,w)\to(\infty,z)).
\]
Convergence in the product filter allows \(w\) to vary independently of
\(h\). For each \(z\in N\cap(A\setminus pA)\), suppose a single \(g\in G\)
satisfies \(gz\in pA\) and, for every \(r\in L\), there is an orbit
direction \(u\) with \(u-g^{-1}r\in L\).

Then near each such \(z\) one can replace the indicator of \(x+L\),
where \(p^{h+1}x\) is in a fixed neighborhood of \(z\) and \(h\) is
sufficiently large, by an \(L\)-invariant test supported pointwise in
\(p^{-h}A\). Its value under any distribution agrees with the original
value provided that the distribution is invariant on tests of a fixed
compact open translation level under a fixed compact set of group
elements. The neighborhood, compact set, level and threshold can all be
chosen before \(x\) and the distribution.
