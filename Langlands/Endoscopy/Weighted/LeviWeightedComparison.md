# The covering Levi factor at each weighted representative

This is a consequence of `CoveringLevi.MatchedExpansion.compare` and
`original_expansion` for the comparison in Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §5.4 (5)–(6), pp. 154–155. It takes
`CoveringLevi.PinnedAlignment` as input. In particular the matched expansions,
compatibility of their characters and the identification of the group weight
are hypotheses.

In `CoveringLevi.PinnedAlignment`, `point` transports a rational representative
of the covering Levi to the pinned Lie algebra. `factor` evaluates the Lie
factor there. `aligned` uses the given bijections of refined indices and puts
`MatchedExpansion.scalar` on each twist. Thus `descent` uses one common
factor on all faces and a scalar independent of both class and transporter.

`read` inverts the injective embedding of the covering Levi on its image
and applies the pinned identification. Its default value off the image is
irrelevant by `read_point`. At the index of a refined pair \((x,a)\), the
alignment identifies this inverse image with the image of `scOrbitPoint`,
which uses \(a^{-1} X_{\mathrm{SC}} a\). Applying the matched comparison here
proves `compare`. Reading back the same point gives `expansion`. With the
integral expansion, `term` then gives the component-order multiple of the
original transfer term as the sum over faces and refined orbits with that
one scalar.

`Normalization` collects a common root comparison, a change of pinning and
two unit-coset memberships. `scalar_one` uses these data and the Frobenius
test for the matched pinning. Finally `original` uses the hypotheses of
`original_expansion` to choose the heights and normalized quotient measures.
The class descent formula gives the grouping with the computed scalars and,
when the normalization data and Frobenius tests hold at every twist, the
grouping with the original Lie rows for those same measures.
