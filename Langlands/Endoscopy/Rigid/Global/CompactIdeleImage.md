# Compactness of the norm-one image of equivariant idèles

Fix a level $i$ and a finite Galois extension $E/F$ inside the algebraic closure such that the subgroup fixing $E$ is contained in the level subgroup. Let $X$ be the relation lattice of the permutation resolution at $i$, and write $J_E$ and $C_E$ for the idèles and idèle classes. Write $C_E^1$ for the kernel of the absolute value on classes.

`LevelFirst.normImage` is the subgroup of $C_E^X$ consisting of maps with values in $C_E^1$ which can be lifted to Galois-equivariant homomorphisms $X\to J_E$. It has the topology of pointwise convergence. This group arises from applying the norm-one reduction `exists_normOne_ideleC` to the degree-one comparison in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §3.5, Lemma 3.5.3. Its compactness is an auxiliary result for this resolution.

`isCompact_normImage` applies the compact image lemma `isCompact_equivImage`. The lattice $X$ is finite free over $\mathbb Z$. A section of restriction to $\mathrm{Gal}(E/F)$ gives representatives for both actions, since the subgroup fixing $E$ acts trivially on $X$ and the idèle action is defined by restriction. Each such idèle operator is continuous and preserves the kernel of the projection to classes.

The principal idèles inject continuously into the discrete principal adèles by forgetting the inverse. They are therefore discrete and closed in the Hausdorff idèle group, so the quotient $C_E$ is Hausdorff. The norm-one classes form a compact and hence closed subgroup. Finally `NormOneIdeleClass.exists_isCompact_fundamentalSet` gives a compact set of idèles meeting each norm-one class. These are the required topological hypotheses.
