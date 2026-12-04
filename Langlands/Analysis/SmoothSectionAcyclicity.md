# Acyclicity of smooth sections

`smoothSections` represents smooth fields on an open subset by their zero extensions. Assume that the action on fields is induced by transport along a group action on the base, followed by a linear map on the fiber. Given smooth orbit cutoff weights, `groupCohomology_isZero_succ_smoothSections` proves vanishing of the positive-degree group cohomology of this representation.

The orbit map embeds a section into the representation coinduced from the trivial subgroup. The retraction averages a family of sections by applying the inverse group element to each entry and multiplying by its cutoff weight. The sum is locally finite, so the resulting section is smooth. The covariance of the weights and right translation of the index give equivariance. The sum-one identity gives the retraction property. Vanishing follows by Shapiro's lemma.

This is the acyclicity step for smooth sections in the invariant differential-form approach of Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition, VII.2.2–2.7, printed pp. 139–142 (retained source `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256 `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`).
