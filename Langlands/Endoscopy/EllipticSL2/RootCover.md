# Pulling the symmetric orbit cover back along the root of SL₂

Use the elliptic torus $T=E^1$ of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, and its coordinate with roots $\{2,-2\}$. The following is the group of points in the construction of Kaletha, *On L-embeddings and double covers of tori over local fields*, Definition 3.1.1 and Remark 3.1.3, pp. 1237–1238. We work with the underlying groups and do not supply a topology.

For $E=F(\sqrt d)$, let $N=N_{E/F}(E^\times)$. `normSubgroup` is $N$ in $F^\times$ and `scalarNorms` is its image in $E^\times$. There is one symmetric orbit, so the multiplication of the kernel factors is the identity. The projection for that orbit is the map `orbitProjection` on $E^\times/N$ induced by $x\mapsto x/\bar x$. The positive root on $T$ gives the squaring map, so the pullback `rootCover` consists of pairs
$$
 (z,[x])\in T\times E^\times/N,\qquad x/\bar x=z^2.
$$
In particular the quotient by scalar norms occurs before taking the pullback.

`rootSection` gives the homomorphic section $z\mapsto (z,[z])$ since $z/\bar z=z^2$. The scalar kernel map `rootKernel` sends $u$ to $(1,[u])$. By injectivity of the scalar inclusion its kernel is exactly $N$. In characteristic zero `rootEquiv` identifies the pullback with the direct product via
$$
 T\times F^\times/N\longrightarrow\text{rootCover},\qquad (z,[u])\longmapsto (z,[zu]).
$$
Projection recovers $z$ and the kernel computation gives injectivity on the remaining coordinate. Surjectivity follows from `hilbertMap_eq_one_iff` since $x/z$ has Hilbert image one. `rootCover_cases` supplies a representative of this form for any point.

For $d$ nonsquare under `LocalClasses d`, `rootSplit` gives a group isomorphism with $T\times\mathbb Z^\times$. By `rootSplit_fst` and `rootSplit_snd`, the coordinates of $(z,[zu])$ are precisely $z$ and $\kappa_{E/F}(u)$. This is the root cover of the torus. Identifying it with a cover constructed from an endoscopic datum requires a separate comparison.
