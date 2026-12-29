# The intermediary subgroup for the dual comparison

`IntermediaryStatement` takes a homomorphism $p:E\to W$ and a torus map $i:T\to\ker(p)$ whose image is its own centralizer in the kernel. Suppose each $w$ admits a lift acting on $i(T)$ by the prescribed action $\alpha(w)$ on $T$. Then the subgroup $U$ of all such lifts is closed and $U\to W$ is an open quotient map. The image of $i$ lies in $U$ and the fibers of $U\to W$ are its translates.

Here $E$ is a Hausdorff $\sigma$-compact topological group and $W$ a Hausdorff Baire topological group. The projection and the orbit maps $w\mapsto i(\alpha(w)t)$ must be continuous. The definition of the subgroup uses the equality $xi(t)=i(\alpha(p(x))t)x$. The torus can be any commutative group, and the conclusion identifies the fibers using its image even when $i$ is not injective.

In the comparison of embeddings in the presence of a z-pair, $E$ is the endoscopic extension and $T$ is the dual of the endoscopic torus. The hypothesis `Realizable` isolates the existence of lifts for that action, separate from the description of the kernel and quotient topology.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 p. 44, the subgroup acting by the specified Galois action and its quotient by the dual torus.
