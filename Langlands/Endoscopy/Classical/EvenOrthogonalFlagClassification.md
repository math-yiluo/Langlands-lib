# Standard isotropic flags in the connected even orthogonal groups

For the split group of dimension $2m+2$, $m>0$, `Split.flagNodes` records the standard maximal stabilizers whose intersection is the flag stabilizer. A common cut of dimension less than $m$ selects the corresponding common node. A completion selects its own terminal node. The common cut of dimension $m$ selects **both** terminal nodes, even when the flag also records a completion.

The last rule follows from `Split.inf_completion` and `Split.last_iff`. The two completions have dimension $m+1$, are distinct and contain the common $m$-space. The dimension of their intersection therefore forces equality with this space. Preserving both completions preserves the intersection. Conversely a determinant-one isometry preserving the common $m$-space preserves both completions by `stabilizes_completion`.

`Split.flagNodes_surjective` encodes every set of nodes by a chain and at most one completion. `Split.stabilizer_eq` checks the intersection formula on points. The classification of rational parabolics by conjugate intersections now yields `Split.parabolic_iff` for arbitrary flags. By `Split.flag_maximal_iff`, a conjugate flag stabilizer is maximal proper precisely for a singleton set of nodes. In particular `Split.not_maximal_of_last` excludes every flag with a cut at $m$.

For nonsquare $d$ no completion exists and `Binary.flag_maximal_iff` uses the singleton condition on the ordinary cut indices, including the possibility of a cut at $m$. These criteria concern the connected group and use no action by a determinant-minus-one element.
