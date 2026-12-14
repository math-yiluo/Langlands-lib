# Good regular powers in the contracting tests

This local refinement of `KPFixedCentreRaySupport` puts the ray tests on the good regular locus used in comparing the two sides of the trace formula. It is derived for the extra regular place in Flicker–Kazhdan, *Metaplectic correspondence* (1986), §§19–20.

For a central extension by $\mu_n(F)$, `kp_good_of_regular_power` shows that any lift of a regular semisimple $g^n$ is good. An element centralizing $g^n$ already centralizes $g$. Its lift therefore commutes with the $n$th power of a lift of $g$, since the commutator is central and killed by $n$. Every lift of $g^n$ differs from this power by a central element.

Assume $n$ is nonzero in the local field. The power subgroup of $F^\times$ is open. Requiring every diagonal entry to belong to this subgroup defines an open neighborhood of the identity in the matrix group. By cofinality it contains a principal level $J_d$ of positive depth. In particular every diagonal in $J_d$ admits a diagonal $n$th root, as expressed by `kp_exists_diagonal_power_level`.

`IsKPSplitRayPower` records conjugacy to an $n$th power of a diagonal with prescribed ordered root valuations and distinct powered entries. The theorem `kpContractingTest_power_level` gives this property for projections of all points where the contracting test is nonzero, and gives membership of the points themselves in `goodRegularLocus`. The same $d$ works for every compact open subgroup projecting into $J_d$ and every exponent $k>0$. Indeed the diagonal perturbation from `kpContractingTest_diagonal` has a diagonal root by the preceding argument. Multiplying it by the original ray at $k$ gives the desired root, and strict monotonicity of positive powers on the value group recovers its valuations.
