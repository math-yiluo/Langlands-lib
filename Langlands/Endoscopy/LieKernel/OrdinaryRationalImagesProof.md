# Ordinary rows and rational Lie algebra images

`ordinaryRationalImages` proves `OrdinaryRationalImagesStatement` for the endoscopic group $H$ and the quasi-split group $S$. The inner form $G$ occurs in the ordinary context and in the compatibility hypothesis. The rational targets constructed here lie in the Lie algebra of $S$.

The argument combines the following consequences of the given rational image.

* `OrdinaryRootRecovery.carriesRoots` matches coroots using the dual data and recovers the corresponding roots from the compatible invariant forms on that image.
* `MatchedCharts.of_image` expresses the rational image in pinned coordinates. `MatchedCharts.lifts` then uses its rational torus isomorphism and root compatibility to lift every Weyl correction of the source Galois action to the target.

Given a row, write $v$ for its source tangent in the pinned torus and $a$ for its pinned isomorphism. Regularity of $da\,v$ implies regularity of $v$, so `PinnedChart.nonempty` supplies the source chart. The lifting property gives a Galois-stable Weyl orbit for $da\,v$. Apply `OrdinaryToralRational.rational` with the rational splitting of $S$ to obtain a rational vector $z$ diagonalized to $da\,v$. This gives the two matching charts in `charts_of_row`. The descent result `MatchedCharts.image` supplies a rational torus isomorphism and proves that $z$ is an image. Conversely, `MatchedCharts.mem_rows` reads off a row directly from any rational image in these coordinates.

Finally take any image of $y$ at $z$ and let $y'=\operatorname{Ad}(h)y$ over the closure. A diagonalizer of $y$ composed with $h^{-1}$ diagonalizes $y'$ to exactly the same $v$. The lemma `MatchedCharts.stable_source` builds a new source chart and retains the entire target chart, the pinned isomorphism and both pinned tangent vectors. Applying the descent result again proves that the original rational $z$ is an image of $y'$.
