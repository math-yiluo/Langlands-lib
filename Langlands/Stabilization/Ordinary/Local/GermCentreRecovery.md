# Recovering the measured identities on all geometric distributions

This is a local reduction motivated by the use of the diagonal germ
identities (3.4) and (3.7) in Arthur, *A stable trace formula III*, §3,
pp. 30–38, and the regular-to-singular passage in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.7.4,
pp. 401–405. We isolate a criterion using the top germs on the entire
equisingular filters. Its converse direction uses `GermConsequencesLaws`.

Fix a characteristic zero nonarchimedean local field, a local triplet and
a source Levi. `GermCentreCover W` asks for one stable class parameter
on the Levi such that **each nonempty semisimple fibre** equals the fibre
of some centre in \(W\). The centre can use a different parameter.
`GermCentreRecoveryStatement` first asserts that the geometric distribution
space is the sum of the spaces over the centres in \(W\). For each choice
of stable rows it asserts the analogous sum of stable spaces. Neither
sum has a directness requirement.

The two further assertions have separate induction hypotheses, one for
lower weighted integrals and one for lower germs in each case.

* Suppose measured agreement holds on `regularGeom L`, and at each
  centre in \(W\) there exists a paired expansion with an ambient centre
  containing its image. Measured agreement on the whole geometric source
  is equivalent to the top endoscopic and invariant germs agreeing
  eventually, with values in the ambient centre, for **every** such
  expansion at every centre in \(W\).
* Suppose measured stability holds on the stable part of `regularGeom L`
  for every system \(Z\). Require a stable expansion as in the statement
  at each centre for every \(Z\), again with containment. Stability on
  the whole stable geometric source for every system is equivalent to
  eventual stable support of the top germ over the ambient centre for
  **every** such expansion.

The measured hypotheses and conclusions use the orbital quotient with its
fixed measures. The tests in the regular hypotheses are unrestricted in
the comparison and range over the ambient stable kernel in the stability
assertion. The reduction supplies neither the regular hypotheses, the
cover and expansions, nor the top germ comparisons. It does not assert
an individual proper endoscopic datum identity or the compound splitting
formulas.
