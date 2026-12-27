# Transfer of the diagonal Shalika germ

Fix a nonarchimedean local field of characteristic zero, a source space $M$
and a germ centre $D$ with parameter $c$. Write $g_M$ for `D.ordinary`.
The diagonal here refers to the germ from a group to itself.

`GermDiagonalTransferStatement` first treats a single endoscopic datum for
$M$. Let $T$ denote transfer on distributions. Take stable fibres with
parameter $q$, and a continuous closed map $d$ to the parameter space of $D$
with finite fibres. `FibreGermMap` also requires determining matching rows and
agreement of the parameters via $d$ on the norm locus. Put $V=d^{-1}\{c\}$
and use the Shalika projection $g$ on the stable test quotient at the **whole**
set $V$. Its image lies in `stableGeom`, and
$$
 T(g\delta)=g_M(T\delta)
$$
holds eventually in `nearClasses` for $q$ at $V$. The eventual equality is
between distributions, so it holds simultaneously on all tests.

For a Levi $M$ of $X$ and `ComparisonInputs` for that Levi, impose the same
conditions on each Levi transfer $T_i$. There is a filter of lifts $a$ with
`LocalGermLifts` for the coordinate filters near $V_i$ restricted to inverse
images of the equisingular values. Write $Ta=\sum_i T_i a_i$, $I^{\mathcal E}$
for the descended endoscopic integral and $J_i$ for `individual` formed from
the given stable integrals. Eventually on this filter both identities hold
$$
 g_M(Ta)=\sum_i T_i(g_i a_i),\qquad
 I^{\mathcal E}(g_M(Ta))=\sum_i J_i(g_i a_i).
$$

The first identity for a single transfer is the ordinary version of the
display just before (8) in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.2.6, p. 270. The sums use the
decomposition in (5) and the diagonal case of the construction in (6),
p. 269. Applying the descended integral to the projected tuple isolates the
Levi term in the endoscopic expansion of Arthur, *A stable trace formula III*,
§3, (3.3), p. 30. The assertion leaves the geometric parameter maps as
hypotheses and does not address the vanishing for proper inclusions in (8).
