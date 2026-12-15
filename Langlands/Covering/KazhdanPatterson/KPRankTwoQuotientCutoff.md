# Compact height cutoffs on the norm-one quotient

`quotientCutoff` imposes `HeightCutoff` on a representative in the norm-one subgroup, with the same simple root, direction and radius. `mem_quotientCutoff` shows that this condition is independent of the representative by reindexing rational translates. Its inverse image is an intersection of closed half-spaces pulled back along continuous height evaluations, so the cutoff is closed by the quotient topology.

For one simple root and a positive direction $Y$, `isCompact_quotientCutoff` embeds the cutoff of radius $R$ as a closed subset of the compact characteristic region of parameter $RY$. Choose Siegel factors with `exists_siegelCovering_rationalCovering`. Every class has a representative in a characteristic product for some parameter by `characteristicRegion_covering_of_siegelCovering`. Removing the unipotent and compact factors preserves the minimal height. Hence the Levi point still meets the required upper bound at parameter $RY$ by `weight_pos_iff_root_pos`. Its lower bound and coroot span condition remain unchanged.

`eventually_mem_quotientCutoff` uses `CommonCuspHeight` to bound the heights of all translates by the larger of the threshold and the simple-root value at the chosen translate. Dividing by the positive evaluation on $Y$ gives a radius beyond which the class belongs to every cutoff.
