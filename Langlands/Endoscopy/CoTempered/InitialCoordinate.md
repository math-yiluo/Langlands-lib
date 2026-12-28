# Testing the new GL coordinate with earlier factors attached

`InitialCoordinateStatement` identifies the two tests needed to apply `InitialPrefix` in the ordered Jacquet calculation. This is a derived step for the standard module in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. Assume `StarCuspidalSliceStatement` and `StarProductQuotientStatement`.

Let $G,R$ be Hausdorff locally compact totally disconnected topological groups, $M$ a group with topology and $e:M\simeq G\times R$ a multiplicative homeomorphism. Fix a smooth admissible irreducible complex representation $\xi$ of $G$. Take an `InitialSites.Site` on $R$ over a local field $E$, so that $c:R\simeq\mathrm{GL}_n(E)\times H_0$ is a chart with $n>0$ and $\rho$ the chosen irreducible supercuspidal GL factor. Let $f:M\simeq\mathrm{GL}_n(E)\times H$ be a second chart with $H$ a local group. Require
$$
e(f^{-1}(a,1))=(1,c^{-1}(a,1))\qquad(a\in\mathrm{GL}_n(E)).
$$

For an admissible irreducible smooth complex representation $A$ of $R$, take the simple class of $e^*(\xi\boxtimes A)$, with its irreducibility supplied explicitly. The occurrence test `Site.keeps` along $f$ for $\rho$ holds on this class exactly when $A$ is isomorphic to $c^*(\rho\boxtimes\tau)$ for an admissible irreducible label $\tau$ of $H_0$, using its chosen model. The chart condition concerns only the embedded GL subgroup.
