# The ambient connected centralizer at each surviving torsion point

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153, uses the hyperspecial subgroup of the connected centralizer at an integral translate of the torsion point. The comparison is with the original Levi and parabolic of §5.2, using the good position in §4.3, p. 142.

Fix `K` from `GeometricTarget.CompactFamily`. Given a survivor $i$ and `HasRootNorms`, `exists_common` uses the bound and ambient position of the pinned datum to obtain the common comparisons $S$ of `DiagramFrameCommon`. For each surviving $k$, `exists_attached` constructs `Attached S k` as follows.

1. Use the integral torsion coordinate $u$ of $k$, which exists independently of any rational Lie representative. The chart identifies the translated origin with the torsion point of the row, so `chart.torsion` gives the required prime-to-residue-characteristic power relation in the ambient group.
2. Take the smooth fixed group of the ambient automorphism and use its identity component. On the original Levi, the automorphism is the one in `S.model k`. This follows on geometric points by the translated-origin formula and the identity for the relative transporter based at $i$.
3. Apply `diagramCentralizerModels` with the **prescribed target model** of that comparison. `models` records the split torus centralizer, a maximally split maximal torus and the intersections for the ambient group, Levi and torus on rational and unramified points.

`Attached.face` applies `diagramCentralizerFace` to exhibit one cocharacter defining the original parabolic and Levi and their intersections with the connected centralizer. `factor` identifies the composite on rational points. `large` and `large_factor` write the same map in coordinates of the common source via the integral isomorphism. Finally `neutral_range` uses the corrected embedding's rational image and cancels the two changes of coordinates $t_k t_i^{-1}$ and $t_i$. The image is exactly the subgroup `classes.N` in the component count.
