# Interpolation on a locally finite family of closed orbits

`ClosedOrbits π ν` packages the topological and measure hypotheses used to
prescribe adelic orbital integrals. The parameter spaces \(Y_i\) can be
different for each index. Their maps \(\pi_i\) into \(X\) are closed embeddings
with disjoint, locally finite images. Each measure \(\nu_i\) gives positive
measure to nonempty open sets and finite measure to compact sets.

For a locally compact Hausdorff \(X\) and Borel spaces \(Y_i\),
`ClosedOrbits.exists_test_iff` characterizes the tables
\[
 w_i=\int_{Y_i} f(\pi_i(y))\,d\nu_i(y)
\]
of continuous complex functions of compact support with nonzero locus in a
given open \(U\). Exactly the finitely supported tables occur for which
every orbit with \(w_i\ne 0\) meets \(U\).

This is a topological consequence of Mathlib's Urysohn lemma
`exists_continuous_one_zero_of_isCompact` and local finiteness. A compact set
meets only finitely many images. Conversely, for each nonzero entry take a
point on its orbit in \(U\). The union of all the other images is closed
by `LocallyFinite.isClosed_iUnion`. Choose a nonnegative compactly supported
bump equal to one at the point and zero on that union and outside \(U\).
Its pullback has compact support by the closed embedding and positive
integral by `integral_pos_of_integrable_nonneg_nonzero`. Rescale to the
prescribed value and add the finitely many tests. On any orbit at most
one summand survives. This construction imposes continuity and compact
support, with no differentiability or product decomposition asserted.
