# Projection to level outside a finite set

For a restricted product $G$ of groups $G_i$ with distinguished subgroups $K_i$, `kpOutsideLevel K S` consists of families lying in every $K_i$ and equal to the identity on $S$.

`KPOutsideLevelCompressionStatement` takes commuting unitary actions $π$ of $G$ and $σ$ of a group $H$ on one Hilbert space, jointly irreducible for closed invariant subspaces. Assume a nonzero vector fixed by the outside level for some finite exceptional set. Choose a finite type $V$ and an embedding $v:V\hookrightarrow ι$ of the selected places. At every place outside its image assume the space fixed by $K_i$ is nonzero and the compressions to this space of all translations by $G_i$ are scalar.

Then the orthogonal projection $P$ to the outside level for the image of $v$ is nonzero and idempotent. It commutes with $σ$ and each selected local action $τ_{v(w)}$. For each $g\in G$ there is $c\in\mathbb C$ such that

$$Pπ(g)P=c\Big(\prod_{w\in V}τ_{v(w)}(g_{v(w)})\Big)P.$$

The product is taken in the order `Finset.univ.toList`.

## Origin

This internal restricted product lemma provides the outside idempotent for a finite product of local character traces. Its hypotheses on local compressions allow multiplicities in the ambient Hilbert space. Joint irreducibility lets one impose the missing local fixed conditions one at a time, and the restricted product condition leaves only finitely many nontrivial local compressions in each coefficient.
