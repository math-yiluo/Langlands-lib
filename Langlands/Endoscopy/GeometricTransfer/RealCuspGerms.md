# Equivariant compact representatives of signed germs

The covariance and signed extension conditions in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.13 pp. 101–102, (2) and (3), motivate the following local construction on a source patch $P$. It prepares functions for a local realization of orbital integrals.

`Patch.Symmetry` supplies a finite group $W$ of symmetries acting by continuous real linear automorphisms of the chart space and a character $\chi$ with values in $\mathbb C^\times$. For each $g$ and each sufficiently small $x$ in the patch locus, $gx$ belongs to that locus and the points are related with a multiplier $a$ satisfying
$$
  \operatorname{sign}(gx) a = \chi(g)\operatorname{sign}(x).
$$
Thus a covariant function $\varphi$ gives a signed germ with character $\chi$. The symmetry data are hypotheses.

`Symmetry.average` takes the mean of $\chi(g)^{-1} f(gx)$ over $W$. Right translation reindexes this sum and proves the character law `Transforms` everywhere. The average preserves smoothness. If $f$ agrees with the signed pullback of $\varphi$ along the locus near zero, continuity of each action and finiteness give a common neighbourhood where all the summands before normalization have that same value.

In finite dimension `Symmetry.compact` starts from the smooth extension given by `Patch.Regular`. Inside any prescribed neighbourhood of zero choose a closed ball of positive radius. A second closed ball about zero can be taken small enough that the extension is smooth there and every group element takes the second ball into the first. Multiply the extension by a smooth bump supported in the second ball and equal to one near zero. The product is smooth everywhere because it vanishes on the open complement of that ball. Its average vanishes outside the first ball by applying the inverse group element. This gives a smooth compactly supported function with global character law and the required signed values near zero on the locus.
