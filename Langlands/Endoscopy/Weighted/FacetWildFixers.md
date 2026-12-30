# Full fixer membership after a change of position

Let \(C\) be a chart over a framed nonarchimedean local field with tame
grading and finite residue field \(k\). Suppose `WaldspurgerGood N (ringChar k)`
and `Module.finrank ℤ D.X ≤ N`. Assume \(C\) is normalized by the given
words and realizes the transport \(t\), and take positions \(v,w\) for
\(t\) and a choice of coordinates. The comparison uses the rational
characterization of the full fixer in `FixesRational.fixesRational`.
Valuation height zero is independent of the position.
It remains to compare the rational Lie lattices. Assume their coordinate
valuations lie on a common grid with positive denominator \(e\) whenever
finite, and that `Wild.Near R e v w`
holds from \(v\) to \(w\).

Group the root coordinates and the toral block by the change
\(\Delta_a=w_a-v_a\) of their shifts. At each depth at \(v\),
`Wild.Preserves` requires that vanishing of the input leading term on
one such group forces vanishing of the transformed leading term there.
`Preserves.congr` applies this test to differences of vectors.

For `fixes_nearby` assume the element fixes \(v\) and both it and its
inverse satisfy this vanishing condition. Given a depth \(s\) at \(w\),
`NoCrossing.exists_cut` and `Gridded.detect` realize its lattice inside a
lattice of depth \(d\) at \(v\). Membership there requires vanishing of
the leading term on all coordinates with \(d-v_a<s-w_a\). These are
exactly the groups with \(\Delta_a<s-d\). The element and its inverse
therefore carry the new lattice into itself. This proves the required
equivalence of rational bounds at every depth.

For `fixes_original`, only \(v\) needs to be a position for \(t\).
Here `Near.equal_cut` identifies each old lattice with
a new one by testing all finite grid valuations. Infinite valuations
satisfy both bounds. Thus fixing \(w\) implies fixing \(v\) without a
further condition on leading terms.
