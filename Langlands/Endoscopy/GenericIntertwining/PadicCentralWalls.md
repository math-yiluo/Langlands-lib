# Central characters and the adjacent height condition

`PadicCentralWallsStatement` is a sufficient geometric criterion for the wall hypothesis in `PadicAdjacentRegularityStatement`. Its motivation is the imaginary-axis regularity used with the cocycle of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, §1.7, Proposition 1.7.2 and the paragraph preceding it. The criterion is derived here from the geometry of the frame and the character extension argument of `HeightExtension`.

Fix a common Levi $M$, a subgroup $K$, a homomorphism $H$ from $M$ to integral block heights, a frame $A$, a Levi datum $L$, and a family of lattice vectors $w_i$ (`wt`) indexed by a nonempty finite type. Assume the following.

* Every $w_i$ belongs to the split center of $L$.
* Every compact subset of each standard radical lies in a compact subgroup of that radical.
* Each parabolic with Levi $M$ in the specified chamber system has `HeightData` for $K,H$.
* `ArthurNormalization.CentralWalls` holds as described below.

## Centrality and extension

For every ordered pair $P,Q$ with a unique separating Levi $T$, `CentralWalls` asks for two properties.

1. There is an integral vector $r$ such that every $x$ in the split center of $L$ with $r\cdot x=0$ is central in $T$ in the frame, meaning that all its torus values commute with the matrices of $T$. The vector may vanish on the block weights. No coroot condition on $r$ is imposed.
2. Whenever $b w_j-c w_i$ is central in $T$ for integers $b,c$, the height combination $bH_j-cH_i$ on $M$ extends to a continuous integer-valued character of a closed subgroup containing $P$ and $Q$. The subgroup may depend on the combination. This is `LeviParabolic.ExtendsCentral`.

## Conclusion

`ArthurNormalization.AdjacentHeightWalls` holds. For each such pair there is a nonzero continuous complex linear functional on the twist space. For each parameter in its kernel, every element of the radical of $Q$ has a $P K$ decomposition whose projected Levi height pairs trivially with that parameter. Every block exponent from the two sets of Levi weights for $P\cap T$ and $Q\cap T$ also vanishes there.

The criterion leaves the centrality and extension properties as hypotheses. The scalar comparison and adjoint tests for regularity are separate from this geometric assertion.
