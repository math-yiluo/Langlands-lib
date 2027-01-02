# The system at the child point

For the order of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.6.1, pp. 376–378 and vol. 2, VII.5.1–2, pp. 812–817,
the second group before passage to its derived cover is the neutral
centralizer at $\epsilon$ on the endoscopic side. This file states the
calculation in a child torus chart.

`endoscopicPairs` uses the signed test on the full family of endoscopic
roots. A dual point on the resolution can be used even if it is not fixed
by the original Galois action. `ChildChart` identifies this whole system
with the root pairs of the untwisted child and identifies the parameter
change with inverse torus transport after accounting for a central origin
$z$. In `Site.Child` the change acts by the raw map at the given torus
index. The chambers in this summand have the geometric reading of
`PrenormParameters.ChamberComparison`.

If $m$ is the parent point and $c$ the torus identification from the
parent quotient to the child torus, `epsilon` is $c(m)z$. `Child.roots`
selects from the child root pairs the characters taking value one at
this point. `DescentChildSystemsStatement` asks for the following results.

* The given child parameter has this conorm coordinate.
* Pulling these pairs back along $c$ gives exactly `Site.rightPairs`.
  This is the signed endoscopic test followed by the unit test at $m$.
* `Site.Direction` exists. It gives an action on the full quotient lattice,
  a regular height with stable signs on the selected pairs and agreement
  of the selected coroot action with the corrected action on absolute
  roots. The latter action also preserves the selected absolute lifts.

This is a derived statement. The point comparison uses the raw change and
admissibility. The central origin disappears in every root evaluation.
Transport of the ordinary root datum and of the normalized child action
uses the Weyl and Galois equations of `Change` on the entire torus. The
positive system on the centralizer comes from the child chamber before
the parent adjustment. The statement assumes the full child chart and
does not assert that every stable-class map determines such a chart.
