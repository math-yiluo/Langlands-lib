# Centralizers and intersections with fixed dual centres

`InducedCenterIntersectionsStatement` gives the three intersections of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, p. 168 using the distinct Galois actions and tori of pp. 159–161 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). It formulates a general restriction of centrality first.

`PlacedDual D Γ` specifies a complex dual group, a closed embedding into the complex dual group of $D$ compatible with torus coordinates, and a pinned action of $\Gamma$. `center`, `fixed` and `torus` are the images in those coordinates of the full centre, its fixed subgroup and the full torus. `B.LiesIn A` asks the embedding of $B$ to factor through that of $A$ as group schemes. `A.AgreesOnCenter B` only compares the two actions on points of the centre of $A$ lying in the torus of $B$. Under these hypotheses the first conclusion is
$$
 Z_A\cap Z_B^\Gamma= Z_A^\Gamma\cap T_B.
$$
The restriction of centrality in this formula concerns group schemes, using the complex dual realization of the coroot annihilator as in `Ngo.dualCentre_map`.

`PlacedInduction` realizes the fixed centres of an `EndoscopicLifts` family. It includes the two subgroup inclusions and the identity-component descriptions of the centralizers in the Levi and the ambient group, the latter for every representative of each lift. The ambient and Levi translation groups impose both the twist and the respective pinned action. The induced fixed centres use their own pinned actions.

`PlacedInduction.Twisted` makes the comparison groups the full centres of $\widehat G,\widehat M$, takes the ambient torus to be the whole coordinate torus, identifies the tori of $\widehat{M'}$ and $\widehat{G[s']}$ with $T=(\widehat T^{\widehat\theta})^0$ and specifies the agreements on centres. The second conclusion reads
$$
 Z_M\cap Z_{M'}^\Gamma=Z_M^{\widehat\theta,\Gamma}\cap T,\qquad
 Z_G\cap Z_{M'}^\Gamma=Z_G^{\widehat\theta,\Gamma}\cap T,\qquad
 Z_G\cap Z_{G[s']}^\Gamma=Z_G\cap Z_{M'}^\Gamma
$$
for every lift, writing subscripts for the corresponding dual groups. This statement assumes the embeddings, their torus identifications and the indicated action agreements. It imposes no ellipticity test on the induced lifts.
