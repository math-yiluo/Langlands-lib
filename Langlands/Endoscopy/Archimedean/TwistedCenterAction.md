# The action of a twisted space on the enveloping center

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, pp. 427–428 the infinitesimal character equation uses a single twist on Weyl orbits, whereas covariance uses a point of the twisted space. `TwistedCenterActionStatement` derives the corresponding independence on the enveloping center for a topological twisted space over a real reductive group of inner type.

Let $G$ have maximal compact subgroup $K$ as specified by the real reductive group structure. The left and right actions on the twisted space $D$ are continuous and their orbit maps open. Write $\mathrm{Ad}(\delta)$ for the automorphism of $G$ defined by $\mathrm{Ad}(\delta)(g)\delta=\delta g$.

* There is a point $\delta$ such that $K\delta\subseteq\delta K$. One can conjugate the compact subgroup $\mathrm{Ad}(\delta_0)^{-1}K$ into $K$ and translate $\delta_0$ on the right accordingly.
* At every point $\delta$ there is a unique real Lie automorphism $A$ satisfying `IsTwistedDifferential`, the relation $\exp(AX)\delta=\delta\exp X$ for all real $X$. This is the differential of the topological group automorphism $\mathrm{Ad}(\delta)$.
* If $G$ is of inner type, there is a unique complex algebra automorphism of the enveloping center induced at every point by the complexification of this differential. Indeed left translation of the point by $g$ composes the differential with $\mathrm{Ad}(g)$ on the output, whose complexification acts trivially on the center.

The first two conclusions are independent of inner type. The first is the compact condition in `TwistedInfinitesimalCharacterStatement`, and the third allows the corresponding parameter calculation to be made at any such point.
