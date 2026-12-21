# Pullback of global endoscopic data

`Langlands.Endoscopy.Data.GlobalEndoscopicDatum.weilPullback` changes the
global and local groups in the [localization construction](../../Endoscopy/Data/Localization.md).
The motivating case is the passage from Galois to Weil groups in ordinary
stabilization. The construction works for the twisted matrix model as well.

Write $f_i:W_i\to W$ and $g_i:V_i\to V$ for the localization maps. Suppose
continuous homomorphisms $\pi:V\to W$ and $q_i:V_i\to W_i$ satisfy
$\pi g_i=f_i q_i$. Pull the subgroup back along
$(x,v)\mapsto(x,\pi(v))$, leaving the semisimple element unchanged. The
prescribed cocycle and the actual cocycle both pull back along $\pi$.
Each local central coboundary still works after composition with $q_i$
by the commuting square. `weilPullback_dual` identifies the two dual
subgroups in the same matrix group.

## What density gives

Suppose $\pi$ has dense image. There is no density hypothesis on the
individual $q_i$ for the following comparisons.

* `EndoscopicDatum.isElliptic_weilPullback_iff` identifies the ellipticity
  conditions for an endoscopic datum and its pullback.
* `GlobalEndoscopicDatum.isEquivalence_weilPullback_iff` says that the
  very same matrices give equivalences in both models.
  `equivalent_weilPullback_iff` follows by existential quantification.
* `GlobalEndoscopicDatum.weilPullbackOut` identifies the groups of outer
  automorphisms in the sense of [LocalizationOut](../../Endoscopy/Data/LocalizationOut.md).
  `weilPullbackOut_mk` describes the map on representatives.

These results follow from the splitting and relative closedness in
[`EndoscopicDatum`](../../Endoscopy/Data/Basic.md).
For a continuous section $c$ of the endoscopic subgroup and a point $y$
over $w$, put $k=y c(w)^{-1}$. The points $k c(w')$ lie in the same
subgroup and depend continuously on $w'$. When $w'$ comes from $V$ they
lift to the pullback. Thus any closed condition in the ambient L-group
holding on all lifted points holds at $y$. `EndoscopicDatum.induction_of_dense`
formalizes this argument.

Apply the closed condition first to membership in another endoscopic
subgroup after conjugation. Using the inverse matrix as well recovers
equality of conjugate subgroups. Apply it also to commutation with a
fixed matrix. The set whose identity component enters ellipticity is
then unchanged. Finally, the automorphism subgroup agrees on both
sides by the equivalence criterion, and the subgroup acting by inner
automorphisms agrees by equality of the dual subgroups. Taking quotients
gives the stated isomorphism.

All comparisons concern data obtained by pullback. They give no descent
or splitting for an arbitrary datum over $V$.
