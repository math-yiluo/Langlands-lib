# Evaluation on the two fixed centres and on the twisted subgroup

Write $U=Z(\widehat G)^\Gamma$, $V=Z(\widehat H)^\Gamma$ and $\kappa_G=(U^0)^{\widehat\theta}$. Here $\widehat G$ is the dual of the connected ambient group. These are the groups used by Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VI.6.2 printed p. 706 and Arthur, *The Endoscopic Classification of Representations*, (3.2.4) pp. 135–136. The normalization in each case counts components for the complex topology.

`FixedCoordinatesStatement` identifies these three matrix groups for any [global realization](Global.md). If $M_G,M_H$ are its centre character modules, the first two identifications are topological group isomorphisms
\[
 U\simeq\operatorname{Hom}(M_G,\mathbb C^\times)^\Gamma,\qquad
 V\simeq\operatorname{Hom}(M_H,\mathbb C^\times)^\Gamma.
\]
The characters recover the original matrices under the inverse evaluation maps. For $X=(M_G)_\Gamma/\mathrm{torsion}$ the third isomorphism is
\[
 \kappa_G\simeq \operatorname{Hom}(X,\mathbb C^\times)^\theta.
\]
Here a character recovers its matrix after pullback along $M_G\twoheadrightarrow X$. The right side is [Kappa](Kappa.md). The statement includes equality of all three component orders with those in character coordinates, and strict positivity of the three indices, hence finiteness.

The first comparison uses the density of the projection to $\Gamma$ and open action kernels. The quotient by torsion in the third comparison comes from the component map on the dual of the coinvariants in [Components](../../Endoscopy/LocalDuality/Components.md). The identification is with the fixed points of the connected ambient centre. Passage to fixed points of the quotient torus involves the further restriction map of [Kappa](Kappa.md).
