# Compact open levels and the auxiliary unit

Arthur, *A stable trace formula III*, §5, p. 62 describes component support by the trace transform. In the proof of Corollary 5.2, pp. 71–73, the unit at an auxiliary unramified place supplies a parabolic component. The following are local criteria for these support arguments on the ordinary source group.

For a compact open subgroup $K$, `sourceLevelKernel` is the span of distribution characters of admissible representations with the specified central action and with $K$-fixed space of dimension zero. Admissibility makes the fixed space finite dimensional. The corner trace formula shows that each generator kills every compactly supported bi-$K$-invariant test. Span induction gives `sourceLevelKernel_zero`.

`SourceLevelFinite` requires that at every compact open level only finitely many indices in the chosen set $P$ have a row outside this span. For a compact-modulo-centre test, choose a common compact open level for its compact representative. `SourceLevelFinite.active` then gives finite support in $P$ for its full source transform, also after restricting the indices to any subset.

`sourceLevelUnit` applies `normalizedSourceAverage` to the indicator of $K$ divided by its Haar mass. On each admissible character with matching central action, `fullSourceRow_average` removes the central average. The subgroup indicator trace formula cancels the remaining Haar factor, giving the complex cast of the fixed-space dimension. Hence this unit kills the entire span above.

If a central translate of $x$ belongs to $K$, its ordinary height vanishes by compactness, and the central shift vanishes in the height quotient. Thus the average is supported at free height zero. `sourceLevelUnit_mem` places it in the window for $s$ whenever every row outside $s$ belongs to `sourceLevelKernel`. Application to the singleton unramified parabolic component needs this last representation-theoretic input. The argument neither classifies spherical representations nor proves invariance of a global expression under adjoining a place.
