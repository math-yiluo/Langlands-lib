# The stable link and its reduction to the bottom Levi

In the quasisplit inner case Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VIII.4.1(ii), pp. 970 and 972, give the identity
\[
 {}^c S_M^G(\delta,f)=\sum_{L\in\mathcal L(M)}
 S_M^L(\delta,{}^c S\theta_L^G(f)).
\]
`StableSystem.LinkFormula` states this for a family of ambient groups with a
fixed bottom distribution. The left hand side is the recursive subtraction
`stableIntegral` on ordinary test classes. On the right, `Y G l` represents
the stable almost compact quotient for the intermediate Levi, `θ G l` its
stable compact theta map on ordinary inputs, and `P G l` the stable weighted
form at the fixed distribution. The statement works for any such linear maps
satisfying the term identifications below. In particular it does not require
a prior descent of the left hand side at the ambient group.

`StableLinkStatement` assumes the ordinary link VIII.1.9(3) and `LinkData`.
For each ambient group and input the latter provides two descriptions of the
principal datum.

* `LinkExpansion.Principal` identifies the compact principal value and the
  ordinary weighted forms, with common stable projection at the bottom and
  equality of the two theta values higher up, as in VIII.4.1(i).
* `LinkExpansion` gives the parameter projection, the centre weights, the
  stable evaluations and the transfer formula for the assembled endoscopic
  theta classes. Its lower forms agree with those in the first description.
  `fullWeight` includes the identity parameter `none` with coefficient one.
  Its individual terms evaluate `P G l` at `θ G l f`.

For each proper parameter the Levi spaces in the smaller group correspond
bijectively to elliptic projections by equality of split components, as on
p. 971. `LinkData` requires equality of the individual terms under that
bijection, using the chosen ordinary lift of the transferred class. In the
application the lower stable maps factor through stable classes. These are
geometric and transfer hypotheses. The stable link itself is to be deduced
simultaneously at every group in the subtraction system.

The last clause gives VIII.4.2(1), p. 973, when the higher theta values all
vanish. The vanishing hypothesis is explicit.
