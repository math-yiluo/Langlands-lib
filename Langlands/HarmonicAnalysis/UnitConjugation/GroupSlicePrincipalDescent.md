# Principal descent of regular orbital vanishing on a group slice

`groupSliceConjugation` takes a map \(m\colon U\to E\) from a clopen invariant
subset of a finite-dimensional algebra \(B\) and sends \((g,x)\) to
\(g\,m(x)\,g^{-1}\). Assume that this map has principal fibers under a closed
group inclusion \(j\colon H\to E\) and an open continuous homomorphism
\(p\colon H\to B^\times\) of image \(\Gamma\). A fiber consists of the
pairs \((g j(h),p(h)^{-1}xp(h))\). In the fiber of \((1,x)\), pairs with
second coordinate \(x\) give the continuous group isomorphism
`groupSliceCentralizerEquiv` from \(p^{-1}(B^\times_x)\) to \(E_{m(x)}\).

For a test supported in the clopen saturation of \(m(U)\), principal fiber
averaging gives a product test that pushes forward to its restriction to
that saturation. `Distribution.exists_principalDescendedDistribution`
expresses evaluation against a conjugation-invariant distribution on \(E\)
as evaluation against a distribution on \(U\) invariant under \(\Gamma\).
The argument extends the latter distribution to \(B\) by clopen cutoff.

At a regular point of \(U\), the centralizer isomorphism transports the
stabilizer Haar measure. The orbital comparison for group slices transfers
vanishing at \(m(x)\) to the \(\Gamma\)-orbital integral at \(x\) of the
first-coordinate average extended by zero. Every conjugate of a point
outside \(U\) stays outside \(U\), so the integrand of that extension vanishes
there. The supplied subgroup orbital density on \(B\) now gives zero
evaluation against the descended distribution, hence zero evaluation on
the original test.

The proof gives the local principal-fiber step in the semisimple descent
used by Li, *La formule des traces pour les revêtements de groupes réductifs
connexes. II. Analyse harmonique locale* (2012), §4.2, from Proposition 4.2.2
through Proposition 4.2.6. Its hypotheses describe the slice geometry,
the right-invariance of Haar measures, and the orbital density input
explicitly.
