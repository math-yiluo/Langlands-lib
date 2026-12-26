# Cuspidality on central and ordinary height slices

Arthur, *A stable trace formula III*, §3, proof of Proposition 3.1(a),
printed p. 34, proves cuspidality of the equivariant class after establishing
(3.1). In §4, proof of Lemma 4.3, pp. 56–57, the unnumbered character
expansion drops the properly induced terms by cuspidality. This module
transports the geometric vanishing condition to the ordinary orbital tests
used in `inducedKernel`. It allows distinct spaces of semisimple classes
before and after taking central orbits.

Use a height chart $D$, orbital chart $O$, subgroup $Z$, character $\zeta$
and a set $S$ of regular indices meeting every central orbit. Under
`IsCentralTranslation` the orbital value of a central test at $zj$ is
$\zeta(z)^{-1}$ times its value at $j$. `centralSliceMap` takes a class
compact modulo $Z$, includes it in the almost compact classes, forgets
equivariance and takes the ordinary compact slice at $y$. This preserves
the orbital chart's Haar coordinates. `eval_centralSliceMap` gives the
translated value above multiplied by $1_{H(zj)=y}$. Applying the map to
`centralComponent` at the same height gives the ordinary slice directly.
On representatives the additional cutoff is one on the entire fibre,
so `slice_acCut` proves the identity.

Let $k$ be the locally constant height on central classes, compatible
with the heights of the representatives in $S$. Near a class $d$, the
component at any $y$ agrees with the component at $k(d)$ times the
indicator of $k(d)\in y+L(Z)$, where $L$ is the linear height.
Their difference after scaling thus belongs to the subspace `vanishing`.
By duality, `centralComponent_vanish` extends vanishing on the prescribed
germs at $k(d)$ to their entire linear span at every height.

For a selection $r$ of representatives taking the class filter at $c$
to that at $d$, `centralGerm` restricts an ordinary geometric distribution
by precomposition with `centralSliceMap`. If a test vanishes near $d$,
the evaluation formula at translates of $r(i)$ gives vanishing of its
slice near $c$, proving the support assertion. A continuous map of class
spaces compatible with $r$ suffices for this filter condition.

`isCuspidalOn_of_central` now applies the vanishing result at the ordinary
height of $c$. Its input on induction is that each restricted induced
germ lies in the span of the chosen induced germs at the image class.
This compatibility of induction is a separate hypothesis. No equality
between the two choices of class heights is needed.
