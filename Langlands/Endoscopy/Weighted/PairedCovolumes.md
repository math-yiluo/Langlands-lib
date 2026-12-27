# A common covolume for the two projected relation lattices

For a center presentation $P$ write $W$ for its rational quotient, $q$ for its map to $W$ and $H_L$ for the relations at $L$. `PairedCenterComponents` uses the two subgroups
$$
D_L=q(H_L),\qquad S_L=q(\operatorname{sat} H_L)
$$
of $W$. Here saturation takes place in the original integral group. For a paired interval write $K_L=D_{1,L}\cap D_{2,L}$ as in `PairedTraceScale`.

Take any realization $R$ of the first presentation in a finite-dimensional real inner product space with its Borel structure. The construction in `PairedRealization` supplies one from an invariant frame and its fixed flats. `PairedInterval.covolumes` gives both identities
$$
\frac{\operatorname{covol}(K_L)}{\operatorname{covol}(S_{i,L})}
=[S_{i,L}:K_L],\qquad i=1,2.
$$
All three covolumes use the induced Euclidean volume on the same relative space at $L$. Thus the indices in `PairedTraceCenters` have an interpretation using ordinary lattice covolumes. This calculation concerns the images of the saturated relations. It makes no identification of these images with projections of the full cocharacter groups.

## Proof

`Realization.embed` sends $w$ to $R.f(1\otimes w)$. It is injective by scalar extension and injectivity of the realization. `inFace` takes the preimage of the embedded subgroup along the inclusion of the relative space. For a subgroup commensurable with $D_L$, its embedded real span is the entire relative space. Indeed the defining image equality for a realization gives this for $D_L$, and multiplying by the nonzero relative index in each direction proves equality of spans. Consequently inclusion maps `inFace` back onto the embedded subgroup.

For such a finitely generated subgroup choose an integral basis, using torsion freeness in the rational vector space. Its vectors remain independent over the fraction field, then over the reals after tensoring, and finally after applying the injective realization. They span `inFace` integrally, and the span equality above makes them a real basis of the relative space. This proves `Realization.basis`.

For nested commensurable subgroups with finitely generated upper group, the lower group is finitely generated too. Relative index is preserved under the embedding and under the inclusion of the relative space. Apply the covolume quotient theorem for the integral spans of two real bases to obtain `Realization.covolume_ratio`.

Finally each $S_{i,L}$ is a finitely generated image of a subgroup of a finite free abelian group and contains $D_{i,L}$ with finite index by `PairedCenterComponents`. The paired lattices $D_{1,L}$ and $D_{2,L}$ are commensurable by `PairedInterval`. Hence both $S_{i,L}$ and the intersection $K_L$ satisfy the span hypothesis for the first realization. Applying the quotient theorem twice proves the formulas.
