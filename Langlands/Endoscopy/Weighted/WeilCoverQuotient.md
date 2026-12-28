# The dual quotient for a change of covering group

This group calculation is derived for the pinning normalization problem motivated by Mœglin–Waldspurger I.6.3 (13), p. 164. It supplies the dual projection needed to compare relative constants while retaining both Weil lifts.

Let $e:D_1\to D$ be a map of dual complexes with common degree-zero group, identity in degree zero and a surjection $e_1$ in degree one. Let $Z$ be the Weil torus data for $D_1$. The subgroup `removed` is $N=Z.\mathrm{ad}(\ker e_1)$ in the receiving group $M_1$.

`CoverQuotient.ofNormal` assumes $N$ is normal and invariant under the twist. Equivariance of $e_1$ preserves its kernel. The action on torus coordinates given by $Z$ differs from the Weil action by conjugation, so normality gives invariance of $N$ under the Weil action too. Thus both actions descend to $M_1/N$.

The composite of the larger torus embedding with the quotient has kernel exactly $\ker e_1$, by injectivity of the embedding. Factoring this composite through the surjection $e_1$ gives the injective smaller torus embedding. These maps define a `CoverProjection` with surjective group map and the stated kernel. The group of the Weil lifts is unchanged.

`ofCentral` derives the subgroup conditions from centrality of the image of the kernel and compatible automorphisms of the two tori. For the reverse inclusion in twist invariance it lifts by the inverse automorphism on the larger torus and uses injectivity of the smaller automorphism.
