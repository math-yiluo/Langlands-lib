# The projection and its kernel

`weilLevelAbelianization` proves `WeilLevelAbelianizationStatement`. Write $W$ for the group of coherent families of the transitive system `S`, $p_L:W\to W_{L/F}$ for the projection to a layer $L$ (`S.toLevel L`) and $q_{LK}:W_{L/F}\to W_{K/F}$ for the transition map `S.map` when $K\le L$. Each $q_{LK}$ is a Weil map in the sense of `RelativeWeilGroup.IsWeilMap` (Artin–Tate, Chapter XV, p. 177).

## Neighborhoods are detected at one layer

The private lemma `level_neighborhood` computes the neighborhood filter of $x$ in $W$. The topology of $W$ is induced from the product of the layers, so this filter is the infimum over $L$ of the filters pulled back from $p_L x$. Compatibility $q_{LM}\circ p_L=p_M$ and continuity of $q_{LM}$ make this family directed downwards. Hence any neighborhood of $x$ contains $p_L^{-1}(T)$ for some layer $L$ and some neighborhood $T$ of $p_Lx$. Replacing $L$ by the compositum $K\sqcup L$, the layer may be chosen above any given $K$.

## Openness

In `level_open`, let $V$ be open and $x\in V$. Choose $L\ge K$ and $T$ as above with $p_L^{-1}(T)\subseteq V$. A Weil map is open (`RelativeWeilGroup.IsWeilMap.isOpenMap`), so $q_{LK}(T)$ is a neighborhood of $q_{LK}(p_Lx)=p_Kx$. Every element of $T$ is $p_L y$ for some $y\in W$, by the assumed surjectivity of $p_L$, and then $y\in V$. Thus $q_{LK}(T)\subseteq p_K(V)$, and $p_K(V)$ is open.

## The kernel

Let $U=\ker(W\xrightarrow{p_K}W_{K/F}\to\operatorname{Gal}(K/F))$. In `transition_kernel`, the compatibility `S.projection_map` of the projections to the Galois groups with restriction of automorphisms $\operatorname{Gal}(L/F)\to\operatorname{Gal}(K/F)$ shows that $p_L(U)$ lies in the subgroup `RelativeWeilGroup.levelSubgroup` $U^L_K\subseteq W_{L/F}$, the inverse image of $\operatorname{Gal}(L/K)$ (`RelativeWeilGroup.levelSubgroup_eq_ker`). The reverse inclusion uses the surjectivity of $p_L$. Images commute with commutator subgroups (`Subgroup.map_commutator`). Hence the kernel field `ker_eq` of the Weil map $q_{LK}$ gives
$$
\ker q_{LK}=\overline{p_L([U,U])}.
$$
If $p_K x=1$, then $p_L x\in\ker q_{LK}$ lies in this closure, so any neighborhood $T$ of $p_Lx$ as above meets $p_L([U,U])$. Lifting a point of the intersection gives a point of $[U,U]$ in the original neighborhood, so $x\in\overline{[U,U]}$. For the other inclusion, continuity of $p_K$ maps $\overline{[U,U]}$ into $\overline{p_K([U,U])}$. By the same formula with $L=K$ this is the kernel of the identity transition $q_{KK}$ (`S.map_self`), so it lies in $\ker p_K$.

## Role of the Galois groups and of reciprocity

The finite Galois groups enter only through the projections $W_{L/F}\to\operatorname{Gal}(L/F)$ of the class extensions. They define $U$, and their compatibility with restriction of automorphisms identifies $p_L(U)$ with $U^L_K$. The Galois groups of the layers carry the discrete topology `FiniteGaloisLayer.galoisTopology`, which is the topology of the relative Weil groups used by `S`. No local Weil group, local-to-global map or reciprocity isomorphism occurs in the proof. Hence the geometric reciprocity convention of the local maps plays no role here. The transfer condition `map_restrictionInclusion` of the Weil maps is not used either.
