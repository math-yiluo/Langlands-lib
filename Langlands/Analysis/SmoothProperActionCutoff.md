# Smooth cutoffs for properly discontinuous actions

`nonempty_smoothOrbitCutoff` constructs a family of smooth real weights on an open set in a finite-dimensional real normed space. The group acts on this open set, and its maps admit the indicated smooth ambient coordinates. The action is properly discontinuous and a compact set meets every orbit.

The proof chooses a nonnegative smooth function that is one on the compact set and supported in a relatively compact open neighbourhood. Proper discontinuity bounds the translates that meet a compact neighbourhood of each point. The sum of the translates is consequently smooth on the open set and positive there. Dividing by this sum gives weights that sum to one. Right multiplication reindexes the sum and gives the equivariance rule.

This cutoff is the averaging input in the invariant differential-form approach to group cohomology. The construction provides the local finiteness needed to average arbitrary families of smooth fields in that argument. Compare Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition, VII.2.2–2.7, printed pp. 139–142 (retained source `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256 `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`).
