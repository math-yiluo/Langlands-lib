# Simultaneous unit volumes for split walls

This construction supplies the measure compatibility needed in the split archimedean reduction of AGIKMS v3, §1.7, Theorem 1.8.1 and §§2.1–2.3. It derives a choice of root measures from split models using `RealizedAt.vectorVolume_iff` and `RealizedAt.dilate_unit`.

`RootSpectrum.SplitCharts` requires a split model for each oriented wall between chambers, with compact labels realizing the chambers. It keeps the inner reflected tests, the character data, the specified spectrum and axis, and the compatibility of the Jacquet cells in `SplitWall`. Each model may use its own ambient measure and corresponding scale. By `SplitWall.changeMeasure` the same model works with any ambient measure if the relative scale is recomputed.

For any root bases $B$ and nonzero root measure parameter $r$, `volumeScale` chooses the scalar satisfying the vector volume test on the negative ray, using the opposite ray and the given spectrum. When the ray is realized by a split model for the quotient from $B,r$, this test is equivalent to equality with its relative scale. This proves existence and uniqueness there. No condition is imposed on the choice elsewhere. Applying this to each model after changing the measure proves `SplitCharts.walls` with a single function of direction, even for different charts at the same direction.

`unitBases` first pairs the bases by the Cartan involution. `lineDilation` then multiplies the factors assigned to the two orientations, using the unit dilation of the paired scale on base-positive directions and the identity elsewhere. This is even, so `cartanPaired_unitBases` follows. For a crossing from the base to any compact label, only the base-positive orientation contributes. A wall realizing that direction exists by `SplitWalls.exists_wall`. Applying `RealizedAt.dilate_unit` gives `SplitCharts.unitVectors`, and the vector volume criterion applied to the changed bases gives `SplitCharts.scale_one`.

The assertion concerns crossings from the base. It does not identify these measures with a separately prescribed family or transport analytic hypotheses on the ambient group to the changed measures.
