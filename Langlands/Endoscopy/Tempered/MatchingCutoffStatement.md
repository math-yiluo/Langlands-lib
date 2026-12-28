# Small logarithms on both sides of a matching relation

`Langlands.Endoscopy.Tempered.MatchingCutoffStatement` is a support estimate for the exponential comparison of orbital sums in the local expansion argument of AGIKMS, Appendix D.4, pp. 188–189. It uses the group image relation in [ordinary matching](OrdinaryFactorNeighborhoodStatement.md).

Work over a characteristic-zero nonarchimedean local field \(F\) with algebraic closure \(K\) and an ordinary context \(C\) for connected reductive groups \(G,S,H\). For a neighborhood \(V\) of zero in the Lie algebra of \(H\), `ChartRows.LogNear H V h` means that \(h\) admits a rational logarithm \(y\) and some \(t\in H(F)\) satisfies
\[
  \operatorname{Ad}(t^{-1})y\in V,\qquad
  \exp(\operatorname{Ad}(t^{-1})y)=t^{-1}ht.
\]

* If \(h\) matches \(g\) and \(x\) exponentiates to \(g\), then some \(y\) exponentiates to \(h\) with a Lie diagram at \((y,x)\). Also \(h\) belongs to the [quasi-split row locus](QuasiSplitRowsStatement.md).
* For every \(V\) as above, all sufficiently small \(h'\) near the identity have the following property. Each \(h\) in their geometric conjugacy class over the separable closure that belongs to the quasi-split row locus satisfies `LogNear H V h`. This assertion applies even when \(h\) has no matching point in \(G(F)\).
* Suppose the ordinary Lie data have the stated geometry, finite transversals, admissible cutoffs and square homogeneity. For all \(g\) sufficiently near the identity, every \(h\) matching \(g\) satisfies `LogNear H V h`.
