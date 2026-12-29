# Action of a normalizing lift on the ambient dual torus

In Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, the endoscopic Weyl group embeds in the fixed part of
the ambient Weyl group. The discrepancy between the two pinned Galois actions
on the torus inclusion also takes values in this fixed part.
`MatrixNormalizerStatement` isolates the common calculation for a single lift.

For a matrix chart $C$, let $J$ be `C.torusAt x`, the pinned embedding of the
ambient dual torus conjugated by the matrix of $x$. For an endoscopic datum $D$
and a subgroup $B$ of the matrix group, assume that $J$ has image equal to
the centralizer of $B$ in the ambient dual group. Assume also that $D.s$ acts
in these coordinates by the dual action of the inverse pinned twist.

Let $(g,w)$ belong to the endoscopic extension, with $g$ normalizing $B$.
The conclusion gives an ambient Weyl element $v$ commuting with the pinned
twist. In the coordinates $J$, conjugation by $g$ acts by the dual action of
$v\,\mathrm{star}(\rho(w))$, with the star action applied first. The
intended $B$ is the image of the endoscopic dual torus. The statement allows
any subgroup satisfying the two hypotheses and makes no assertion about
choosing lifts as $w$ varies.
