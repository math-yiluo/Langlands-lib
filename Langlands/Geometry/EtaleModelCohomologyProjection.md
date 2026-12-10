# Cohomology pullback along a composite projection

Suppose \(p:Y\to X\) and \(c:X\to M\) compose to \(q:Y\to M\), and let \(g:Y\to Y\) be an endomorphism over \(X\). A coefficient sheaf on \(M\) can be pulled back to \(Y\) along \(q\) or along \(c\) and then \(p\). In `modelCohomologyPullback_paste`, the inverse-image comparison between these two sheaves intertwines their cohomology pullbacks along \(g\).

The proof expands the coefficient maps in `modelCohomologyPullback` and uses naturality of the cohomology pullback to move the coefficient comparison inside the cohomology functor. The remaining equality is `projectionInverseImageIso_paste` applied to the inverse-image squares for \(p\), \(c\), and \(g\).
