# Compact open subgroups for the adjoint actions

`adjointLocal` supplies the nonarchimedean group structure used for the local character expansion.

**Statement.** Let $F$ be a Hausdorff nonarchimedean local field, $\iota$ a finite type with decidable equality, and $G$ a subgroup of the units of the matrix algebra $M_\iota(F)$ that is locally compact in the subspace topology. Then `NonarchimedeanGroup G` and `TotallyDisconnectedSpace G` hold.

**Proof.** The field is totally disconnected (`LocalFieldTopology.totallyDisconnectedSpace`). The matrix space $M_\iota(F)$ is a product of copies of $F$ and so is totally disconnected. The coercion from the units to $M_\iota(F)$ is a continuous injection, so the units are totally disconnected, and hence so is the subgroup $G$. Since $F$ is Hausdorff, so is $G$, and $G$ is a Hausdorff, locally compact, totally disconnected group, that is, locally profinite (`Topology.isLocallyProfinite_of_mathlib`). By van Dantzig's theorem (`Topology.LocallyProfiniteProof.vanDantzig`), every identity neighborhood in $G$ contains a compact open subgroup. Dropping compactness gives `NonarchimedeanGroup G`.
