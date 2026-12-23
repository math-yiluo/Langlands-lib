# The elliptic extension associated to a lift

`PairExtensionStatement` isolates the subgroup construction in R. Kottwitz, *Stable trace formula: elliptic singular terms*, Lemma 9.7, p. 396. The use of individual Galois lifts follows *Stable trace formula: Cuspidal tempered terms*, (7.1.1), pp. 629–630.

Let $j$ be the embedding of the dual of an elliptic torus $T$ in a matrix dual model over a number field. Assume that a point trivial on the simply connected preimage torus has central image. For $u\in\widehat T$ put $s=j(u)$ and suppose $c(\sigma)=j(u(\sigma u)^{-1})$ is a continuous central cocycle. `PairCocycleStatement` gives this situation for lifts of elements of the Kottwitz group.

The conclusion is existence of a subgroup $E$ satisfying `PairLift.IsExtension`. Specifically, $E$ is closed in the product of the ambient complex matrix group and the absolute Galois group $\Gamma$, and lies in the ambient L-group. The element $s$ is semisimple. The kernel $H$ on the matrix side is the identity component of the centralizer of $s$ in $\widehat G$ and contains $j(\widehat T)$. For each $\sigma\in\Gamma$ there is a lift in $E$ inducing the given action on $j(\widehat T)$. On some open subgroup of $\Gamma$ the pairs $(1,\sigma)$ belong to $E$. This last condition makes the action modulo inner automorphisms locally constant since two lifts differ by an element of $H$.

Every $x\in E$ above $\sigma$ satisfies $sxs^{-1}=c(\sigma)x$, where a matrix in the kernel is identified with the pair over the identity. The identity component of the subgroup of $H$ centralizing all of $E$ lies in $Z(\widehat G)$. This is the ellipticity condition. The construction concerns the dual extension, leaving realization by a quasi-split group separate.
